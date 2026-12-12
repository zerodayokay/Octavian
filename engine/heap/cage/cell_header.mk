// Why: every heap cell shares an 8-byte word 0 (and optional 8-byte word 1) whose fields must be accessed safely across mutator, barrier, and concurrent collector threads.
// What: header offsets and GC bit constants (`GranuleBytes`..`GcRemembered`), `NurseryBounds`, `Hv4Status`, `CheckHv4`, `AssertHv4`, and `Cage` word 0, word 1, ref32, value-slot, and aligned-word accessors.
// How: validates cage index, field offset, and alignment via `CheckHv4` in non-Release builds and routes raw memory operations through `cage_raw` with atomic orderings matching each field protocol.

import oct_base.bits
import std.atomic
import std.build
import word

/// Object-cage granule size in bytes (8 bytes).
export const GranuleBytes: u64 = 8

/// Minimum cell header size in bytes (word 0 only).
export const CellHeaderBytes: u64 = 8

/// Standard object header size in bytes (word 0 + word 1).
export const ObjectHeaderBytes: u64 = 16

/// Byte offset of word 0 shape_id (u32, bits 0..31).
export const OffShapeId: u64 = 0

/// Byte offset of word 0 aux8 / object kind byte (u8, bits 32..39).
export const OffAux8: u64 = 4

/// Byte offset of word 0 gc byte (u8, bits 40..47).
export const OffGc: u64 = 5

/// Byte offset of word 0 aux16 / object hash16 (u16, bits 48..63).
export const OffAux16: u64 = 6

/// Byte offset of object word 1 elements ref32 (u32, bits 0..31).
export const OffElements: u64 = 8

/// Byte offset of object word 1 overflow ref32 (u32, bits 32..63).
export const OffOverflow: u64 = 12

/// Mask for the 5-bit elements kind in an object's aux8 byte (bits 0..4; bits 5..7 reserved zero).
export const KindMask: u8 = 0x1F

/// O3 gc byte bit 0: write-barrier fast-path test bit (CT6.2).
export const GcBarrier: u8 = 1 << 0

/// GC byte bit 1: cell is public.
export const GcPublic: u8 = 1 << 1

/// O3 gc byte bit 2: cell is pinned and never moves.
export const GcPinned: u8 = 1 << 2

/// O3 gc byte bit 3: cell has been forwarded; shape_id holds the new cage index (O6).
export const GcForwarded: u8 = 1 << 3

/// O3 gc byte bit 4: cell lives in large-object space (AL6).
export const GcLarge: u8 = 1 << 4

/// O3 gc byte bit 5: sweeper must run finalization hook when cell dies (XM4, EM3).
export const GcFinalize: u8 = 1 << 5

/// O3 gc byte bit 6: cell survived one nursery collection (NU3).
export const GcAged: u8 = 1 << 6

/// O3 gc byte bit 7: cell is in the agent's remembered set or a dirty block (BR3).
export const GcRemembered: u8 = 1 << 7

/// One nursery block's allocated bounds in 8-byte cage-index granules for bounds checks; the agent's
/// nursery gives each cell its block's bounds (`halo.Nursery.Bounds`). Exclusive endpoints at the cage end wrap to 0.
export struct NurseryBounds {
    /// First granule index of the committed 32 KiB nursery block (nonzero, past the 4 MiB null region).
    export start_index: u32
    /// Exclusive granule index of the current bump allocation cursor.
    export top_index: u32
    /// Exclusive granule index of the end of the 32 KiB nursery block.
    export limit_index: u32
}

/// Result of a cell-index and offset validation check.
export enum Hv4Status {
    /// Index, cell size, field offset, and alignment are all valid within the active nursery block.
    Ok
    /// Cage index is zero, outside [start_index, top_index), or cell extends past top_index.
    BadIndex
    /// Field offset or access span extends outside the cell's byte size.
    BadOffset
    /// Field offset is not aligned to the access width.
    BadAlignment
}

/// Validates a raw cell access against one nursery block's bounds (HV4, CS20).
export CheckHv4(
    bounds: NurseryBounds,
    index: u32,
    offset: u64,
    access_width: u64,
    cell_size: u64,
): Hv4Status {
    if index == 0 {
        return Hv4Status.BadIndex
    }
    min_start := NullRegionSize >> 3
    max_block_granules := BlockSize >> 3
    if u64(bounds.start_index) < min_start || (bounds.start_index & 4095) != 0 {
        return Hv4Status.BadIndex
    }
    // A wrapped endpoint is only valid when it is within one block of the aligned start.
    limit := bounds.limit_index -% bounds.start_index
    top := bounds.top_index -% bounds.start_index
    offset_in_block := index -% bounds.start_index
    if u64(limit) > max_block_granules || top > limit || offset_in_block >= top {
        return Hv4Status.BadIndex
    }
    if cell_size < CellHeaderBytes || (cell_size & 7) != 0 {
        return Hv4Status.BadIndex
    }
    if (cell_size >> 3) > u64(top -% offset_in_block) {
        return Hv4Status.BadIndex
    }
    valid_width := access_width == 1 || access_width == 2 || access_width == 4 || access_width == 8
    if !valid_width || offset > cell_size || access_width > (cell_size -% offset) {
        return Hv4Status.BadOffset
    }
    if (offset & (access_width -% 1)) != 0 {
        return Hv4Status.BadAlignment
    }
    return Hv4Status.Ok
}

/// Enforces cell-bounds checks in non-Release builds (Dev, Test, Checked).
export AssertHv4(
    bounds: NurseryBounds,
    index: u32,
    offset: u64,
    access_width: u64,
    cell_size: u64,
) {
    if build.Profile != build.ProfileKind.Release {
        st := CheckHv4(bounds, index, offset, access_width, cell_size)
        // INVARIANT HV4: every raw cell access in non-Release builds targets a valid cell index and aligned in-bounds offset in the active nursery block.
        Assert(st == Hv4Status.Ok)
    }
}

/// Checks that `[index * 8 + offset, index * 8 + offset + width)` lies inside the committed usable object cage
/// (`[NullRegionSize, UsableCageSize)`) without u64 wraparound and that offset is aligned to power-of-two width in
/// all build profiles (including Release).
CellFieldAddr(c: &Cage, index: u32, offset: u64, width: u64): ?uint {
    usable := c.ObjUsableSize()
    if width == 0 || (width & (width -% 1)) != 0 || (offset & (width -% 1)) != 0 {
        return none
    }
    if offset >= usable || width > (usable -% offset) {
        return none
    }
    index_off := u64(index) << bits.GranuleShift
    if index_off < NullRegionSize || index_off >= usable || offset >= (usable -% index_off) {
        return none
    }
    byte_off := index_off +% offset
    if (byte_off & (width -% 1)) != 0 || width > (usable -% byte_off) {
        return none
    }
    return some(Trunc[uint](c.ObjBase() +% byte_off))
}

Cage.FieldAtomic8(&self, index: u32, field_offset: u64): ?&atomic.Atomic[u8] from self {
    addr := CellFieldAddr(self, index, field_offset, 1) else {
        return none
    }
    return some(CageFieldRef[atomic.Atomic[u8]](self, addr))
}

Cage.FieldAtomic16(&self, index: u32, field_offset: u64): ?&atomic.Atomic[u16] from self {
    addr := CellFieldAddr(self, index, field_offset, 2) else {
        return none
    }
    return some(CageFieldRef[atomic.Atomic[u16]](self, addr))
}

Cage.FieldAtomic32(&self, index: u32, field_offset: u64): ?&atomic.Atomic[u32] from self {
    addr := CellFieldAddr(self, index, field_offset, 4) else {
        return none
    }
    return some(CageFieldRef[atomic.Atomic[u32]](self, addr))
}

/// Initializes word 0 of a newly bump-allocated cell using four plain field-width stores (O2, AL1, VH B7).
/// Never performs an 8-byte access to word 0.
/// Precondition: index lies in a committed read-write nursery block matching bounds.
export Cage.InitWord0(
    &self,
    bounds: NurseryBounds,
    index: u32,
    cell_size: u64,
    shape_id: u32,
    aux8: u8,
    gc: u8,
    aux16: u16,
): bool {
    AssertHv4(bounds, index, OffShapeId, 4, cell_size)
    AssertHv4(bounds, index, OffAux8, 1, cell_size)
    AssertHv4(bounds, index, OffGc, 1, cell_size)
    AssertHv4(bounds, index, OffAux16, 2, cell_size)
    addr := CellFieldAddr(self, index, OffShapeId, CellHeaderBytes) else {
        return false
    }
    CageWrite[u32](addr +% Trunc[uint](OffShapeId), shape_id)
    CageWrite[u8](addr +% Trunc[uint](OffAux8), aux8)
    CageWrite[u8](addr +% Trunc[uint](OffGc), gc)
    CageWrite[u16](addr +% Trunc[uint](OffAux16), aux16)
    return true
}

/// Reads word 0 shape_id (bytes 0..3) with a 4-byte relaxed atomic load (O2).
/// Precondition: index lies in a committed readable nursery block matching bounds.
export Cage.LoadShapeId(&self, bounds: NurseryBounds, index: u32, cell_size: u64): u32 {
    AssertHv4(bounds, index, OffShapeId, 4, cell_size)
    p := self.FieldAtomic32(index, OffShapeId) else {
        return 0
    }
    // relaxed; mutator read of own cell shape_id (O2)
    return p.Load(atomic.Relaxed)
}

/// Reads word 0 shape_id (bytes 0..3) with a 4-byte acquire atomic load (O2, OS5).
/// Precondition: index lies in a committed readable nursery block matching bounds.
export Cage.LoadShapeIdAcquire(&self, bounds: NurseryBounds, index: u32, cell_size: u64): u32 {
    AssertHv4(bounds, index, OffShapeId, 4, cell_size)
    p := self.FieldAtomic32(index, OffShapeId) else {
        return 0
    }
    // acquire; pairs with the release store in Cage.StoreShapeId (OS5)
    return p.Load(atomic.Acquire)
}

/// Writes word 0 shape_id (bytes 0..3) with a 4-byte release atomic store (O2, OS5).
/// Precondition: index lies in a committed read-write nursery block matching bounds.
export Cage.StoreShapeId(&self, bounds: NurseryBounds, index: u32, cell_size: u64, shape_id: u32): bool {
    AssertHv4(bounds, index, OffShapeId, 4, cell_size)
    p := self.FieldAtomic32(index, OffShapeId) else {
        return false
    }
    // release; pairs with the acquire load in Cage.LoadShapeIdAcquire (O2, OS5)
    p.Store(shape_id, atomic.Release)
    return true
}

/// Reads word 0 aux8 / kind byte (byte 4) with a 1-byte relaxed atomic load (O2).
/// Precondition: index lies in a committed readable nursery block matching bounds.
export Cage.LoadAux8(&self, bounds: NurseryBounds, index: u32, cell_size: u64): u8 {
    AssertHv4(bounds, index, OffAux8, 1, cell_size)
    p := self.FieldAtomic8(index, OffAux8) else {
        return 0
    }
    // relaxed; 1-byte field-width read of aux8/kind (O2)
    return p.Load(atomic.Relaxed)
}

/// Writes word 0 aux8 / kind byte (byte 4) with a 1-byte relaxed atomic store (O2).
/// Precondition: index lies in a committed read-write nursery block matching bounds.
export Cage.StoreAux8(&self, bounds: NurseryBounds, index: u32, cell_size: u64, val: u8): bool {
    AssertHv4(bounds, index, OffAux8, 1, cell_size)
    p := self.FieldAtomic8(index, OffAux8) else {
        return false
    }
    // relaxed; 1-byte field-width write of aux8/kind (O2)
    p.Store(val, atomic.Relaxed)
    return true
}

/// Sets bits in word 0 aux8 (byte 4) via 1-byte relaxed atomic fetch-or (O2 string flags).
/// Precondition: index lies in a committed read-write nursery block matching bounds.
export Cage.FetchOrAux8(&self, bounds: NurseryBounds, index: u32, cell_size: u64, flag_bits: u8): u8 {
    AssertHv4(bounds, index, OffAux8, 1, cell_size)
    p := self.FieldAtomic8(index, OffAux8) else {
        return 0
    }
    // relaxed; 1-byte fetch-or on private string aux8 flags (O2)
    return p.FetchOr(flag_bits, atomic.Relaxed)
}

/// Reads word 0 gc byte (byte 5) with a 1-byte acquire atomic load (O2, O3, O6).
/// Precondition: index lies in a committed readable nursery block matching bounds.
export Cage.LoadGc(&self, bounds: NurseryBounds, index: u32, cell_size: u64): u8 {
    AssertHv4(bounds, index, OffGc, 1, cell_size)
    p := self.FieldAtomic8(index, OffGc) else {
        return 0
    }
    // acquire; pairs with the release fetch-or in Cage.FetchOrGcRelease and Cage.ForwardCell (O6)
    return p.Load(atomic.Acquire)
}

/// Sets bits in word 0 gc byte (byte 5) via 1-byte relaxed atomic fetch-or (O2, O3).
/// Precondition: index lies in a committed read-write nursery block matching bounds.
export Cage.FetchOrGc(&self, bounds: NurseryBounds, index: u32, cell_size: u64, flag_bits: u8): u8 {
    AssertHv4(bounds, index, OffGc, 1, cell_size)
    p := self.FieldAtomic8(index, OffGc) else {
        return 0
    }
    // relaxed; 1-byte atomic bit set on gc byte (O2, O3)
    return p.FetchOr(flag_bits, atomic.Relaxed)
}

/// Sets bits in word 0 gc byte (byte 5) via 1-byte release atomic fetch-or (O2, O3, O6).
/// Precondition: index lies in a committed read-write nursery block matching bounds.
export Cage.FetchOrGcRelease(&self, bounds: NurseryBounds, index: u32, cell_size: u64, flag_bits: u8): u8 {
    AssertHv4(bounds, index, OffGc, 1, cell_size)
    p := self.FieldAtomic8(index, OffGc) else {
        return 0
    }
    // release; pairs with the acquire load in Cage.LoadGc (O6)
    return p.FetchOr(flag_bits, atomic.Release)
}

/// Clears bits in word 0 gc byte (byte 5) via 1-byte relaxed atomic fetch-and (O2, O3).
/// Precondition: index lies in a committed read-write nursery block matching bounds.
export Cage.FetchAndGc(&self, bounds: NurseryBounds, index: u32, cell_size: u64, mask: u8): u8 {
    AssertHv4(bounds, index, OffGc, 1, cell_size)
    p := self.FieldAtomic8(index, OffGc) else {
        return 0
    }
    // relaxed; 1-byte atomic bit clear on gc byte (O2, O3)
    return p.FetchAnd(mask, atomic.Relaxed)
}

/// Reads word 0 aux16 / hash16 (bytes 6..7) with a 2-byte relaxed atomic load (O2, O5).
/// Precondition: index lies in a committed readable nursery block matching bounds.
export Cage.LoadAux16(&self, bounds: NurseryBounds, index: u32, cell_size: u64): u16 {
    AssertHv4(bounds, index, OffAux16, 2, cell_size)
    p := self.FieldAtomic16(index, OffAux16) else {
        return 0
    }
    // relaxed; 2-byte field-width read of aux16/hash16 (O2, O5)
    return p.Load(atomic.Relaxed)
}

/// Compare-and-swaps word 0 aux16 / hash16 (bytes 6..7) at 2-byte width (O2, O5).
/// Precondition: index lies in a committed read-write nursery block matching bounds.
export Cage.CasAux16(
    &self,
    bounds: NurseryBounds,
    index: u32,
    cell_size: u64,
    expected: u16,
    desired: u16,
): (ok: bool, value: u16) {
    AssertHv4(bounds, index, OffAux16, 2, cell_size)
    p := self.FieldAtomic16(index, OffAux16) else {
        return (ok: false, value: 0)
    }
    // relaxed/relaxed; one-time 2-byte CAS to publish identity hash16 (O2, O5)
    res := p.CompareExchange(expected, desired, atomic.Relaxed, atomic.Relaxed)
    return (ok: res.ok, value: res.value)
}

/// Executes O6 forwarding: 4-byte store of new_index into shape_id (+0) followed by
/// 1-byte release fetch-or of GcForwarded into gc (+5), with zero 8-byte access (O2, O6).
/// Precondition: index lies in a committed read-write nursery block matching bounds and new_index != 0.
export Cage.ForwardCell(
    &self,
    bounds: NurseryBounds,
    index: u32,
    cell_size: u64,
    new_index: u32,
): u8 {
    if new_index == 0 {
        return 0
    }
    AssertHv4(bounds, index, OffShapeId, 4, cell_size)
    AssertHv4(bounds, index, OffGc, 1, cell_size)
    addr := CellFieldAddr(self, index, OffShapeId, CellHeaderBytes) else {
        return 0
    }
    CageWrite[u32](addr +% Trunc[uint](OffShapeId), new_index)
    // release; pairs with the acquire load in Cage.LoadGc
    return CageFieldRef[atomic.Atomic[u8]](self, addr +% Trunc[uint](OffGc)).FetchOr(GcForwarded, atomic.Release)
}

/// Initializes object word 1 (elements at +8, overflow at +12) using two plain 4-byte stores.
/// Never performs an 8-byte access to word 1.
/// Precondition: index lies in a committed read-write nursery block matching bounds and cell_size >= 16.
export Cage.InitWord1(
    &self,
    bounds: NurseryBounds,
    index: u32,
    cell_size: u64,
    elements: u32,
    overflow: u32,
): bool {
    AssertHv4(bounds, index, OffElements, 4, cell_size)
    AssertHv4(bounds, index, OffOverflow, 4, cell_size)
    addr := CellFieldAddr(self, index, OffElements, 8) else {
        return false
    }
    CageWrite[u32](addr, elements)
    CageWrite[u32](addr +% 4, overflow)
    return true
}

/// Reads a 4-byte ref32 field at field_offset >= 8 with a relaxed atomic load.
/// Precondition: index lies in a committed readable nursery block matching bounds and field_offset >= 8 is 4-byte aligned.
export Cage.LoadRef32(
    &self,
    bounds: NurseryBounds,
    index: u32,
    cell_size: u64,
    field_offset: u64,
): u32 {
    if field_offset < CellHeaderBytes {
        return 0
    }
    AssertHv4(bounds, index, field_offset, 4, cell_size)
    p := self.FieldAtomic32(index, field_offset) else {
        return 0
    }
    // relaxed; concurrent-marker-safe 4-byte ref32 load without mixing widths
    return p.Load(atomic.Relaxed)
}

/// Writes a 4-byte ref32 field at field_offset >= 8 with a relaxed atomic store.
/// Precondition: index lies in a committed read-write nursery block matching bounds and field_offset >= 8 is 4-byte aligned.
export Cage.StoreRef32(
    &self,
    bounds: NurseryBounds,
    index: u32,
    cell_size: u64,
    field_offset: u64,
    ref_idx: u32,
): bool {
    if field_offset < CellHeaderBytes {
        return false
    }
    AssertHv4(bounds, index, field_offset, 4, cell_size)
    p := self.FieldAtomic32(index, field_offset) else {
        return false
    }
    // relaxed; concurrent-marker-safe 4-byte ref32 store without mixing widths
    p.Store(ref_idx, atomic.Relaxed)
    return true
}

/// Initializes an 8-byte Value word at field_offset >= 8 with a plain store before publication (AL1, V5).
/// Refuses offsets < 8, so word 0 is never touched by an 8-byte store. Offset 8 is the first internal word of a layout
/// without word 1 (closure cells, accessor pairs, `DynEnv`); an object's word 1 is two `ref32` fields that
/// no caller may pass here, since only the caller knows the layout.
/// Precondition: index lies in a committed read-write nursery block matching bounds and field_offset is 8-byte aligned.
export Cage.InitValueSlot(
    &self,
    bounds: NurseryBounds,
    index: u32,
    cell_size: u64,
    field_offset: u64,
    val: word.Value,
): bool {
    if field_offset < CellHeaderBytes {
        return false
    }
    AssertHv4(bounds, index, field_offset, 8, cell_size)
    addr := CellFieldAddr(self, index, field_offset, 8) else {
        return false
    }
    CageWrite[u64](addr, val)
    return true
}

// Checks that an 8-byte aligned word access lies inside `[ObjectHeaderBytes, cell_size]` on an 8-byte aligned cell size
// bounded by the cage's usable object region (`usable_size`, `[B-1]`).
CheckAlignedWordRange(usable_size: u64, cell_size: u64, field_offset: u64): bool {
    if field_offset < ObjectHeaderBytes || (field_offset & 7) != 0 || cell_size < ObjectHeaderBytes || cell_size > usable_size || (cell_size & 7) != 0 {
        return false
    }
    return field_offset <= cell_size && 8 <= (cell_size -% field_offset)
}

// Returns a borrowed 64-bit atomic handle for an 8-byte aligned cell word at `field_offset >= CellHeaderBytes`.
// Keeps all raw-pointer derivation in one place so safe callers pay zero new unsafe blocks.
// Precondition: `[index * 8, index * 8 + field_offset + 8)` lies in committed cage memory for a live cell.
Cage.FieldAtomic64(&self, index: u32, field_offset: u64): ?&atomic.Atomic[u64] from self {
    if field_offset < CellHeaderBytes {
        return none
    }
    addr := CellFieldAddr(self, index, field_offset, 8) else {
        return none
    }
    return some(CageFieldRef[atomic.Atomic[u64]](self, addr))
}

/// Reads an 8-byte Value word at field_offset >= 8 with a relaxed atomic load. Offset 8 is served for a
/// layout without word 1, with `InitValueSlot`'s caveat: never an object's word 1.
/// Precondition: index lies in a committed readable nursery block matching bounds and field_offset is 8-byte aligned.
export Cage.LoadValueSlot(
    &self,
    bounds: NurseryBounds,
    index: u32,
    cell_size: u64,
    field_offset: u64,
): word.Value {
    if field_offset < CellHeaderBytes {
        return word.Undefined
    }
    AssertHv4(bounds, index, field_offset, 8, cell_size)
    p := self.FieldAtomic64(index, field_offset) else {
        return word.Undefined
    }
    // relaxed; non-tearing 8-byte value load safe under concurrent marking (V5, OS5)
    return (*p).Load(atomic.Relaxed)
}

/// Writes an 8-byte Value word at field_offset >= 8 with a relaxed atomic store. Offset 8 is served for a
/// layout without word 1, with `InitValueSlot`'s caveat: never an object's word 1.
/// Precondition: index lies in a committed read-write nursery block matching bounds and field_offset is 8-byte aligned.
export Cage.StoreValueSlot(
    &self,
    bounds: NurseryBounds,
    index: u32,
    cell_size: u64,
    field_offset: u64,
    val: word.Value,
): bool {
    if field_offset < CellHeaderBytes {
        return false
    }
    AssertHv4(bounds, index, field_offset, 8, cell_size)
    p := self.FieldAtomic64(index, field_offset) else {
        return false
    }
    // relaxed; non-tearing 8-byte value store safe under concurrent marking (V5, OS5)
    (*p).Store(val, atomic.Relaxed)
    return true
}

/// Reads an aligned 8-byte Value word at `field_offset >= ObjectHeaderBytes` using relaxed atomic load (`04 5.1`, `A12`).
/// Safe for public shared structs and shared arrays where concurrent writers race (`04 5`, never torn).
/// Precondition: `[index * 8, index * 8 + cell_size)` lies in committed cage memory for a live cell.
export Cage.LoadAlignedWordRelaxed(
    &self,
    index: u32,
    cell_size: u64,
    field_offset: u64,
): (ok: bool, val: word.Value) {
    if !CheckAlignedWordRange(self.ObjUsableSize(), cell_size, field_offset) {
        return (ok: false, val: word.Undefined)
    }
    p := self.FieldAtomic64(index, field_offset) else {
        return (ok: false, val: word.Undefined)
    }
    // relaxed; pairs with StoreAlignedWordRelaxed for non-tearing 8-byte shared-struct reads (A12)
    val := (*p).Load(atomic.Relaxed)
    return (ok: true, val: val)
}

/// Writes an aligned 8-byte Value word at `field_offset >= ObjectHeaderBytes` using relaxed atomic store (`04 5.1`, `A12`).
/// Safe for public shared structs and shared arrays where concurrent readers/writers race (`04 5`, never torn).
/// Precondition: `[index * 8, index * 8 + cell_size)` lies in committed cage memory for a live cell.
export Cage.StoreAlignedWordRelaxed(
    &self,
    index: u32,
    cell_size: u64,
    field_offset: u64,
    val: word.Value,
): bool {
    if !CheckAlignedWordRange(self.ObjUsableSize(), cell_size, field_offset) {
        return false
    }
    p := self.FieldAtomic64(index, field_offset) else {
        return false
    }
    // relaxed; pairs with LoadAlignedWordRelaxed for non-tearing 8-byte shared-struct writes (A12)
    (*p).Store(val, atomic.Relaxed)
    return true
}

/// Reads an aligned 8-byte Value word at `field_offset >= ObjectHeaderBytes` with sequentially consistent ordering (`04 5`, `Atomics.load`).
/// Precondition: `[index * 8, index * 8 + cell_size)` lies in committed cage memory for a live cell.
export Cage.LoadAlignedWordSeqCst(
    &self,
    index: u32,
    cell_size: u64,
    field_offset: u64,
): (ok: bool, val: word.Value) {
    if !CheckAlignedWordRange(self.ObjUsableSize(), cell_size, field_offset) {
        return (ok: false, val: word.Undefined)
    }
    p := self.FieldAtomic64(index, field_offset) else {
        return (ok: false, val: word.Undefined)
    }
    // seq_cst; pairs with StoreAlignedWordSeqCst, ExchangeAlignedWordSeqCst, and CompareExchangeAlignedWordSeqCst (04 5)
    val := (*p).Load(atomic.SeqCst)
    return (ok: true, val: val)
}

/// Writes an aligned 8-byte Value word at `field_offset >= ObjectHeaderBytes` with sequentially consistent ordering (`04 5`, `Atomics.store`).
/// Precondition: `[index * 8, index * 8 + cell_size)` lies in committed cage memory for a live cell.
export Cage.StoreAlignedWordSeqCst(
    &self,
    index: u32,
    cell_size: u64,
    field_offset: u64,
    val: word.Value,
): bool {
    if !CheckAlignedWordRange(self.ObjUsableSize(), cell_size, field_offset) {
        return false
    }
    p := self.FieldAtomic64(index, field_offset) else {
        return false
    }
    // seq_cst; pairs with LoadAlignedWordSeqCst, ExchangeAlignedWordSeqCst, and CompareExchangeAlignedWordSeqCst (04 5)
    (*p).Store(val, atomic.SeqCst)
    return true
}

/// Atomically replaces an aligned 8-byte Value word at `field_offset >= ObjectHeaderBytes` with seq-cst ordering (`04 5`, `Atomics.exchange`).
/// Precondition: `[index * 8, index * 8 + cell_size)` lies in committed cage memory for a live cell.
export Cage.ExchangeAlignedWordSeqCst(
    &self,
    index: u32,
    cell_size: u64,
    field_offset: u64,
    val: word.Value,
): (ok: bool, prev: word.Value) {
    if !CheckAlignedWordRange(self.ObjUsableSize(), cell_size, field_offset) {
        return (ok: false, prev: word.Undefined)
    }
    p := self.FieldAtomic64(index, field_offset) else {
        return (ok: false, prev: word.Undefined)
    }
    // seq_cst; pairs with LoadAlignedWordSeqCst, StoreAlignedWordSeqCst, and CompareExchangeAlignedWordSeqCst (04 5)
    prev := (*p).Swap(val, atomic.SeqCst)
    return (ok: true, prev: prev)
}

/// Atomically compares and swaps an aligned 8-byte Value word at `field_offset >= ObjectHeaderBytes` with seq-cst ordering (`04 5`, `Atomics.compareExchange`).
/// Precondition: `[index * 8, index * 8 + cell_size)` lies in committed cage memory for a live cell.
export Cage.CompareExchangeAlignedWordSeqCst(
    &self,
    index: u32,
    cell_size: u64,
    field_offset: u64,
    expected: word.Value,
    desired: word.Value,
): (ok: bool, swapped: bool, prev: word.Value) {
    if !CheckAlignedWordRange(self.ObjUsableSize(), cell_size, field_offset) {
        return (ok: false, swapped: false, prev: word.Undefined)
    }
    p := self.FieldAtomic64(index, field_offset) else {
        return (ok: false, swapped: false, prev: word.Undefined)
    }
    // seq_cst; pairs with LoadAlignedWordSeqCst, StoreAlignedWordSeqCst, and ExchangeAlignedWordSeqCst (04 5)
    res := (*p).CompareExchange(expected, desired, atomic.SeqCst, atomic.SeqCst)
    return (ok: true, swapped: res.ok, prev: res.value)
}
