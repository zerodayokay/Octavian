import cage
import oct_base.bits
import std.atomic
import std.build
import word

// HV4's cell check and the one-field cell accesses behind it (HV4, C8, CS20; O2, O5, O11, V5). `CheckCellAccess`
// admits an access only to a cell in a committed live block, at an object-start bit outside the nursery, inside the
// usable cage, aligned and within the cell's size; `BlockCellFieldAddr` adds the cage's own bound, and a refused
// access fails HV4's assertion in non-Release builds. Each `Cell*` accessor then touches one field at its exact width:
// a plain store only to initialize a cell not yet published, an atomic access wherever another task may race the
// field (the shape id, the gc byte, `ref32` fields, `Value` words). `PlaceCellWords` writes a fresh cell's header
// before its start bit is set, so it checks the cage bounds, the cell size and a non-Free block itself in place of
// HV4's start-bit test. Spans over a cell's body are in `cell_access.mk`.

/// Validates a cell access against `BlockTable` (a committed non-Free block descriptor, IM4 object-start bit for
/// old/mixed/public/image blocks, usable cage bounds, field alignment, and cell_size bounds; HV4, C8, CS20).
export BlockTable.CheckCellAccess(
    &self,
    cage_idx: u32,
    offset: u64,
    width: u64,
    cell_size: u64,
): cage.Hv4Status {
    if !ValidExtent(cage_idx, cell_size, self.obj_usable_size) || !self.LiveStart(cage_idx) {
        return cage.Hv4Status.BadIndex
    }
    valid_width := width == 1 || width == 2 || width == 4 || width == 8
    if !valid_width || offset > cell_size || width > (cell_size -% offset) {
        return cage.Hv4Status.BadOffset
    }
    if (offset & (width -% 1)) != 0 {
        return cage.Hv4Status.BadAlignment
    }
    return cage.Hv4Status.Ok
}

// The null guard also excludes index zero. Check both limits before
// subtracting, including on a partially initialized block table.
ValidExtent(idx: u32, size: u64, usable: u64): bool {
    start := bits.CageOffset(idx)
    return start >= cage.NullRegionSize && start < usable &&
        size >= cage.CellHeaderBytes && (size & 7) == 0 && size <= usable -% start
}

const CellBlockShift: u32 = 12

// A local nursery or private block belongs to this agent. Other states
// use the cluster's descriptor and bitmap together when attached. A
// descriptor beyond committed memory always reads free, never an alias.
BlockTable.LiveStart(&self, idx: u32): bool {
    block := idx >> CellBlockShift
    local := TableLoadState(&self.descs, block)
    return local == BlockStateNursery || self.CheckStartBit(idx, block, local)
}

// Older cells need the exact start bit. Shared objects use their
// cluster's descriptor and side tables as a pair.
BlockTable.CheckStartBit(&self, idx: u32, block: u32, local: u8): bool {
    if local != BlockStateOldPrivate {
        if cm := self.cluster_pub {
            state := TableLoadState(&cm.descs, block)
            return state != BlockStateFree && (state == BlockStateNursery ||
                HasStartBitForBlockIn(&cm.chunk_sides, idx, block))
        }
        if local == BlockStateFree { return false }
    }
    return HasStartBitForBlockIn(&self.chunk_sides, idx, block)
}

BlockCellFieldAddr(
    bt: &BlockTable,
    c: &cage.Cage,
    idx: u32,
    offset: u64,
    width: u64,
    cell_size: u64,
): ?uint {
    // All field widths here are constants. Fold alignment and bounds
    // at the caller, then validate the start once against both limits.
    cu := c.ObjUsableSize()
    usable := if bt.obj_usable_size < cu { bt.obj_usable_size } else { cu }
    valid_width := width == 1 || width == 2 || width == 4 || width == 8
    if !valid_width || (offset & (width -% 1)) != 0 || offset > cell_size || width > cell_size -% offset ||
        !ValidExtent(idx, cell_size, usable) || !bt.LiveStart(idx) {
        if build.Profile != build.ProfileKind.Release {
            // INVARIANT HV4: failed cell accesses indicate invalid engine state.
            Assert(false)
        }
        return none
    }
    return some(Trunc[uint](c.DecodeOffset(idx, offset)))
}

InitWord0At(addr: uint, shape_id: u32, aux8: u8, gc: u8, aux16: u16) {
    base := u64(addr)
    RawWrite[u32](base +% cage.OffShapeId, shape_id)
    RawWrite[u8](base +% cage.OffAux8, aux8)
    RawWrite[u8](base +% cage.OffGc, gc)
    RawWrite[u16](base +% cage.OffAux16, aux16)
}

InitWord1At(addr: uint, elements: u32, overflow: u32) {
    base := u64(addr)
    RawWrite[u32](base, elements)
    RawWrite[u32](base +% 4, overflow)
}

/// Initializes words 0 and optionally 1 of a fresh unpublished cell BEFORE setting its IM4 start bit, so
/// concurrent `StartBitsWord` (`Acquire`) + `SetStartBit` (`Release`) readers never observe a zero header (L6-06).
export BlockTable.PlaceCellWords(
    &self,
    c: &cage.Cage,
    idx: u32,
    cell_size: u64,
    shape_id: u32,
    aux8: u8,
    gc: u8,
    aux16: u16,
    write_word1: bool,
    elements: u32,
    overflow: u32,
): bool {
    if idx == 0 {
        return false
    }
    byte_start := bits.CageOffset(idx)
    usable := c.ObjUsableSize()
    if byte_start < cage.NullRegionSize || byte_start >= usable {
        return false
    }
    need := if write_word1 { cage.ObjectHeaderBytes } else { cage.CellHeaderBytes }
    if cell_size < need || (cell_size & 7) != 0 || cell_size > (usable -% byte_start) {
        return false
    }
    if self.LoadState(idx >> 12) == BlockStateFree {
        return false
    }
    addr := Trunc[uint](c.DecodeOffset(idx, 0))
    InitWord0At(addr, shape_id, aux8, gc, aux16)
    if write_word1 {
        InitWord1At(addr +% Trunc[uint](cage.CellHeaderBytes), elements, overflow)
    }
    return true
}

/// Initializes word 0 of a newly placed cell in any live block (old, pinned, public, large, or nursery)
/// at exact field widths without touching word 0 with an 8-byte store (O2, AL4, AL6, HV4).
export BlockTable.CellInitWord0(
    &self,
    c: &cage.Cage,
    idx: u32,
    cell_size: u64,
    shape_id: u32,
    aux8: u8,
    gc: u8,
    aux16: u16,
): bool {
    addr := BlockCellFieldAddr(self, c, idx, cage.OffShapeId, cage.CellHeaderBytes, cell_size) else {
        return false
    }
    InitWord0At(addr, shape_id, aux8, gc, aux16)
    return true
}

/// Initializes word 1 (elements at +8, overflow at +12) at 4-byte widths in any live block (O11, HV4).
export BlockTable.CellInitWord1(
    &self,
    c: &cage.Cage,
    idx: u32,
    cell_size: u64,
    elements: u32,
    overflow: u32,
): bool {
    addr := BlockCellFieldAddr(self, c, idx, cage.OffElements, 8, cell_size) else {
        return false
    }
    InitWord1At(addr, elements, overflow)
    return true
}

LoadAtomicU32Relaxed(addr: uint): u32 {
    // relaxed; concurrent-marker-safe 4-byte cell load (O2, O11)
    return RawAtomicU32(u64(addr)).Load(atomic.Relaxed)
}

StoreAtomicU32(addr: uint, val: u32, release: bool) {
    p := RawAtomicU32(u64(addr))
    if release {
        // release; pairs with acquire loads in markers/readers (O2, OS5)
        p.Store(val, atomic.Release)
    } else {
        // relaxed; concurrent-marker-safe 4-byte ref32 store (O11)
        p.Store(val, atomic.Relaxed)
    }
}

/// Reads word 0 shape_id (bytes 0..3) with a 4-byte relaxed atomic load in any live block (O2, HV4).
export BlockTable.CellLoadShapeId(&self, c: &cage.Cage, idx: u32, cell_size: u64): u32 {
    addr := BlockCellFieldAddr(self, c, idx, cage.OffShapeId, 4, cell_size) else {
        return 0
    }
    return LoadAtomicU32Relaxed(addr)
}

/// Writes word 0 shape_id (bytes 0..3) with a 4-byte release atomic store in any live block (O2, OS5, HV4).
export BlockTable.CellStoreShapeId(&self, c: &cage.Cage, idx: u32, cell_size: u64, shape_id: u32): bool {
    addr := BlockCellFieldAddr(self, c, idx, cage.OffShapeId, 4, cell_size) else {
        return false
    }
    StoreAtomicU32(addr, shape_id, true)
    return true
}

/// Reads word 0 gc byte (byte 5) with a 1-byte acquire atomic load in any live block (O2, O3, HV4).
export BlockTable.CellLoadGc(&self, c: &cage.Cage, idx: u32, cell_size: u64): u8 {
    addr := BlockCellFieldAddr(self, c, idx, cage.OffGc, 1, cell_size) else {
        return 0
    }
    // acquire; pairs with release FetchOr on gc byte (O2, O3, O6)
    return RawAtomicU8(u64(addr)).Load(atomic.Acquire)
}

/// Sets bits in word 0 gc byte (byte 5) via 1-byte relaxed atomic fetch-or in any live block (O2, O3, HV4).
export BlockTable.CellFetchOrGc(&self, c: &cage.Cage, idx: u32, cell_size: u64, flag_bits: u8): u8 {
    addr := BlockCellFieldAddr(self, c, idx, cage.OffGc, 1, cell_size) else {
        return 0
    }
    // relaxed; 1-byte atomic bit set on gc byte (O2, O3)
    return RawAtomicU8(u64(addr)).FetchOr(flag_bits, atomic.Relaxed)
}

/// Clears bits in word 0 gc byte (byte 5) via 1-byte relaxed atomic fetch-and in any live block (O2, O3, HV4).
export BlockTable.CellFetchAndGc(&self, c: &cage.Cage, idx: u32, cell_size: u64, mask: u8): u8 {
    addr := BlockCellFieldAddr(self, c, idx, cage.OffGc, 1, cell_size) else {
        return 0
    }
    // relaxed; 1-byte atomic bit clear on gc byte (O2, O3)
    return RawAtomicU8(u64(addr)).FetchAnd(mask, atomic.Relaxed)
}

/// Reads a 4-byte ref32 field at `field_off >= 8` with a relaxed atomic load in any live block (O11, HV4).
export BlockTable.CellLoadRef32(&self, c: &cage.Cage, idx: u32, cell_size: u64, field_off: u64): u32 {
    if field_off < cage.CellHeaderBytes {
        return 0
    }
    addr := BlockCellFieldAddr(self, c, idx, field_off, 4, cell_size) else {
        return 0
    }
    return LoadAtomicU32Relaxed(addr)
}

/// Writes a 4-byte ref32 field at `field_off >= 8` with a relaxed atomic store in any live block (O11, HV4).
export BlockTable.CellStoreRef32(
    &self,
    c: &cage.Cage,
    idx: u32,
    cell_size: u64,
    field_off: u64,
    ref_idx: u32,
): bool {
    if field_off < cage.CellHeaderBytes {
        return false
    }
    addr := BlockCellFieldAddr(self, c, idx, field_off, 4, cell_size) else {
        return false
    }
    StoreAtomicU32(addr, ref_idx, false)
    return true
}

/// Compare-and-swaps word 0's `hash16` (bytes 6..7) at 2-byte width in any live block: O5's once-only publication
/// of an identity hash's low 16 bits from 0 (O2, HV4). A field that already differs from `expected` is only loaded:
/// no locked write to a line other agents read, and none at all to a read-only image page (02 IMG3), where even a
/// failing compare-and-swap writes and so faults.
export BlockTable.CellCasAux16(&self, c: &cage.Cage, idx: u32, cell_size: u64, expected: u16, desired: u16): (ok: bool, value: u16) {
    addr := BlockCellFieldAddr(self, c, idx, cage.OffAux16, 2, cell_size) else {
        return (ok: false, value: 0)
    }
    p := RawAtomicU16(u64(addr))
    // relaxed; hash16 is a cache of the full hash, which the overflow word or the pinned-hash table orders (O5)
    cur := p.Load(atomic.Relaxed)
    if cur != expected {
        return (ok: false, value: cur)
    }
    // relaxed/relaxed; as above
    res := p.CompareExchange(expected, desired, atomic.Relaxed, atomic.Relaxed)
    return (ok: res.ok, value: res.value)
}

/// Atomically compares-and-swaps a 4-byte u32 field at `field_off >= 8` in any live block (O5, O11, HV4).
export BlockTable.CellCasU32(
    &self,
    c: &cage.Cage,
    idx: u32,
    cell_size: u64,
    field_off: u64,
    expected: u32,
    desired: u32,
): (ok: bool, value: u32) {
    if field_off < cage.CellHeaderBytes {
        return (ok: false, value: 0)
    }
    addr := BlockCellFieldAddr(self, c, idx, field_off, 4, cell_size) else {
        return (ok: false, value: 0)
    }
    // acq_rel/acquire; pairs with a racing CellCasU32 on the same word (a loser's acquire reads the
    // winner's hash, cell.PinnedObjectIdentityHash); one-time 4-byte CAS for O5 overflow identity hash
    // publication
    res := RawAtomicU32(u64(addr)).CompareExchange(expected, desired, atomic.AcqRel, atomic.Acquire)
    return (ok: res.ok, value: res.value)
}

/// Initializes an 8-byte Value word at `field_off >= 8` with a plain store before publication (BR4, AL1, V5). Offset 8
/// is the first internal word of a layout without word 1 (O9); an object's word 1 is two `ref32` fields that no caller
/// may pass here (O2, O11), since only the caller knows the layout.
export BlockTable.CellInitValue(
    &self,
    c: &cage.Cage,
    idx: u32,
    cell_size: u64,
    field_off: u64,
    val: word.Value,
): bool {
    if field_off < cage.CellHeaderBytes {
        return false
    }
    addr := BlockCellFieldAddr(self, c, idx, field_off, 8, cell_size) else {
        return false
    }
    RawWrite[u64](u64(addr), val)
    return true
}

/// Reads an 8-byte Value word at `field_off >= 8` with a relaxed atomic load in any live block (V5, OS5, HV4).
/// Offset 8 is the first internal word of a layout without word 1 (O9); an object's word 1 is two `ref32` fields and
/// is never read through this 8-byte load (O2, O11).
export BlockTable.CellLoadValue(&self, c: &cage.Cage, idx: u32, cell_size: u64, field_off: u64): word.Value {
    if field_off < cage.CellHeaderBytes {
        return word.Undefined
    }
    addr := BlockCellFieldAddr(self, c, idx, field_off, 8, cell_size) else {
        return word.Undefined
    }
    // relaxed; tear-free 8-byte value load safe under concurrent marking (V5, OS5)
    return RawAtomicU64(u64(addr)).Load(atomic.Relaxed)
}

/// Writes an 8-byte Value word at `field_off >= 8` with a relaxed atomic store in any live block (V5, OS5, HV4), with
/// `CellInitValue`'s caveat: offset 8 only for a layout without word 1 (O2, O11).
export BlockTable.CellStoreValue(
    &self,
    c: &cage.Cage,
    idx: u32,
    cell_size: u64,
    field_off: u64,
    val: word.Value,
): bool {
    if field_off < cage.CellHeaderBytes {
        return false
    }
    addr := BlockCellFieldAddr(self, c, idx, field_off, 8, cell_size) else {
        return false
    }
    // relaxed; tear-free 8-byte value store safe under concurrent marking (V5, OS5)
    RawAtomicU64(u64(addr)).Store(val, atomic.Relaxed)
    return true
}
