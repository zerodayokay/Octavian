// Why: strings, scans, and hashes need zero-copy byte spans and atomic aux8/aux16 accessors over live object-cage cells after a single HV4 bounds check.
// What: BlockTable.CellBytes, CellWriteBytes, WriteBufferBytes, MoveBufferBytes, FillRawSlots, StoreRawFields, CellLoadAux8, CellStoreAux8, CellFetchOrAux8, and CellLoadAux16.
// How: validates the cell and byte range (>= offset 8, excluding word 0) once via CellSpanAddr, asserts in non-Release builds on refusal, and accesses aux8/aux16 atomically at sub-word width.

import cage
import std.atomic
import std.build

// Cell access beyond one field: a checked byte span over a cell's body (zero-copy string views, scans, and
// in-place hashing), its write form for a fresh cell, and word 0's `aux8` and `aux16` at their own widths in
// any live block. Each runs HV4's one check (`ReadCell`), then stays inside the cell's own size; a refused span
// fails HV4's assertion in non-Release builds, as `BlockCellFieldAddr`'s field accesses do.
// non-Release builds, as `BlockCellFieldAddr`'s field accesses do.

/// The `len` bytes of cell `idx` (of `cell_size` bytes) from byte `off`, as one slice; none when HV4 refuses the cell
/// or the range leaves it (an assertion in non-Release builds). `off` is at least 8: word 0 is written by other tasks'
/// atomics (the gc byte), so no plain read may cover it. The bytes stay valid while the table is borrowed: freeing
/// or decommitting the block takes the table `mut`, and the cage outlives both.
export BlockTable.CellBytes(&self, c: &cage.Cage, idx: u32, cell_size: u64, off: u64, len: u64): ?[]u8 from self, c {
    addr := self.CellSpanAddr(c, idx, cell_size, off, len) else {
        AssertSpanRefusedHv4()
        return none
    }
    return some(RawSliceBytes[BlockTable](self, u64(addr), Cast[int](len)))
}

/// `CellBytes`' write form: copies `src` into cell `idx` (of `cell_size` bytes) from byte `off` (at least 8) after
/// HV4's one check; false when HV4 refuses the cell or the range leaves it (an assertion in non-Release builds). For a
/// cell its caller has just allocated and not yet published (AL1), as `CellInitValue` is: no other task reads it and
/// no span over it is live. No reference to the cell is handed out, so R19's fresh-memory duty for `mut` results does
/// not arise and the write needs no exclusive borrow of the table (`doc/memory.md:1944`@0373fed2); it stores no loan
/// (`doc/memory.md:1936`@0373fed2).
export BlockTable.CellWriteBytes(&self, c: &cage.Cage, idx: u32, cell_size: u64, off: u64, src: []u8): bool {
    addr := self.CellSpanAddr(c, idx, cell_size, off, Cast[u64](src.Len())) else {
        AssertSpanRefusedHv4()
        return false
    }
    RawCopyBytes(u64(addr), src)
    return true
}

/// Copies a non-overlapping source into a live, unshared ArrayBuffer payload.
/// The caller establishes agent-local, untraced bytes, no outstanding loan of
/// the destination and bounds within the current logical length. Reject an
/// invalid cell span before writing any bytes.
export BlockTable.WriteBufferBytes(&self, c: &cage.Cage, idx: u32, cell_size: u64, off: u64, src: []u8): bool {
    addr := self.CellSpanAddr(c, idx, cell_size, off, Cast[u64](src.Len())) else {
        return false
    }
    if src.Len() != 0 {
        RawCopyBytes(u64(addr), src)
    }
    return true
}

/// Moves bytes between two unshared ArrayBuffer payloads after checking both spans. Returns false
/// on a refused span. Both cells must hold agent-local, untraced raw data with no live byte loans.
/// The caller excludes shared storage and passes offsets past the elements headers. The spans may overlap.
/// No allocation, collection, or callback occurs between address validation and the move.
export BlockTable.MoveBufferBytes(
    &self,
    c: &cage.Cage,
    dst: u32,
    dst_size: u64,
    dst_off: u64,
    src: u32,
    src_size: u64,
    src_off: u64,
    count: u64,
): bool {
    dst_addr := self.CellSpanAddr(c, dst, dst_size, dst_off, count) else {
        return false
    }
    src_addr := self.CellSpanAddr(c, src, src_size, src_off, count) else {
        return false
    }
    if count != 0 {
        RawMoveBytes(dst_addr, src_addr, Cast[int](count))
    }
    return true
}

/// Fill aligned, barrier-free 64-bit slots after a single HV4 check. For a
/// tagged slot the caller must prove neither SATB nor a remembered-set
/// update is required. Reject the entire range before the first write.
export BlockTable.FillRawSlots(&self, c: &cage.Cage, idx: u32, cell_size: u64, off: u64, count: u32, value: u64): bool {
    if off % 8 != 0 {
        return false
    }
    addr := self.CellSpanAddr(c, idx, cell_size, off, u64(count) * 8) else {
        return false
    }
    for i in 0..count {
        // relaxed; the same tear-free slot update as CellStoreValue under concurrent marking.
        RawAtomicU64(u64(addr) +% u64(i) *% 8).Store(value, atomic.Relaxed)
    }
    return true
}

/// Patch non-reference fields of one cell. Reject the whole patch if
/// any field is misaligned or out of bounds. As with FillRawSlots, the
/// caller must rule out both old and new edges that require barriers.
export BlockTable.StoreRawFields(
    &self, c: &cage.Cage, idx: u32, size: u64, offsets: []u64, values: []u64,
): bool {
    r := self.ReadCell(c, idx, size) else { return false }
    return r.StoreRawFields(offsets, values)
}

/// Update non-reference fields on a checked cell before any allocation,
/// collection or callback. The caller must exclude edges needing barriers,
/// just as for BlockTable.StoreRawFields.
export CellReader.StoreRawFields(&self, offsets: []u64, values: []u64): bool {
    if offsets.Len() != values.Len() { return false }
    for off in offsets {
        if off < cage.CellHeaderBytes || off % InitSlotWidth != 0 || off >= self.size { return false }
    }
    for i in 0..offsets.Len() {
        // relaxed; matches CellStoreValue. Fields are tear-free individually.
        RawAtomicU64(u64(self.addr) +% offsets[i]).Store(values[i], atomic.Relaxed)
    }
    return true
}

const InitSlotWidth: u64 = 8

/// Initialize an aligned run of 64-bit fields in a newly allocated,
/// unpublished cell. Callers handling references must finish the range
/// barrier before publication. No part of a refused span is written.
export BlockTable.CellInitWords(
    &self, c: &cage.Cage, idx: u32, cell_size: u64, off: u64, words: []u64,
): bool {
    count := Cast[u64](words.Len())
    if off % InitSlotWidth != 0 || count > cell_size / InitSlotWidth { return false }
    addr := self.CellSpanAddr(c, idx, cell_size, off, count * InitSlotWidth) else {
        return false
    }
    for i in 0..words.Len() {
        RawWrite[u64](u64(addr) +% Cast[u64](i) *% InitSlotWidth, words[i])
    }
    return true
}

const Raw32SlotWidth: u64 = 4

/// Like FillRawSlots for 32-bit fields. The relaxed atomic width matches
/// the ordinary field store, including at an odd slot in a ref32 array.
export BlockTable.FillRaw32Slots(&self, c: &cage.Cage, idx: u32, cell_size: u64, off: u64, count: u32, value: u32): bool {
    if off % Raw32SlotWidth != 0 { return false }
    addr := self.CellSpanAddr(c, idx, cell_size, off, u64(count) * Raw32SlotWidth) else {
        return false
    }
    for i in 0..count {
        // relaxed; the same tear-free write as a single compressed reference.
        RawAtomicU32(u64(addr) +% u64(i) *% Raw32SlotWidth).Store(value, atomic.Relaxed)
    }
    return true
}

/// The address of `[off, off + len)` inside cell `idx`, past word 0 and inside its `cell_size` bytes, after HV4's one
/// check; none otherwise. `len` may be 0 (an empty span at the end of the cell).
BlockTable.CellSpanAddr(&self, c: &cage.Cage, idx: u32, cell_size: u64, off: u64, len: u64): ?uint {
    if off < cage.CellHeaderBytes || off > cell_size || len > cell_size -% off {
        return none
    }
    r := self.ReadCell(c, idx, cell_size) else {
        return none
    }
    return some(r.addr +% Trunc[uint](off))
}

/// The `len` bytes from byte `off` (at least 8) of a cell already read through `ReadCell` (and `Resize`d to its true
/// size), as one slice borrowed as `CellBytes`' is; none when the range leaves the reader's size. The reader passed HV4's
/// one check, so only the span is checked here: a caller reading a cell's header fields and then its body takes one
/// check instead of one per field.
export BlockTable.ReaderBytes(&self, r: &CellReader, off: u64, len: u64): ?[]u8 from self {
    if off < cage.CellHeaderBytes || off > r.size || len > r.size -% off {
        return none
    }
    return some(RawSliceBytes[BlockTable](self, u64(r.addr) +% off, Cast[int](len)))
}

/// HV4's assertion for a span `CellSpanAddr` refused, in non-Release builds: string code names only spans
/// inside its own cells, so a refusal is an engine bug or a corrupted cell. Release builds return the refusal.
AssertSpanRefusedHv4() {
    if build.Profile != build.ProfileKind.Release {
        // INVARIANT HV4: every span of a cell's bytes, read or written, lies inside a live cell past word 0.
        Assert(false)
    }
}

/// Word 0's `aux8` byte of cell `idx` as an atomic, in any live block; none when HV4 refuses the cell (O2).
BlockTable.Aux8Word(&self, c: &cage.Cage, idx: u32, cell_size: u64): ?&atomic.Atomic[u8] from self, c {
    addr := BlockCellFieldAddr(self, c, idx, cage.OffAux8, 1, cell_size) else {
        return none
    }
    return some(RawRef[BlockTable, atomic.Atomic[u8]](self, u64(addr)))
}

/// Word 0's `aux8` (byte 4: a string's flags, an object's kind byte) by a 1-byte relaxed load in any live block; 0 when
/// HV4 refuses the cell (O2, O4).
export BlockTable.CellLoadAux8(&self, c: &cage.Cage, idx: u32, cell_size: u64): u8 {
    w := self.Aux8Word(c, idx, cell_size) else {
        return 0
    }
    // relaxed; a field-width read of a byte its owner writes, ordered by the cell's publication (O2)
    return w.Load(atomic.Relaxed)
}

/// Stores word 0's `aux8` by a 1-byte relaxed store in any live block (O2); false when HV4 refuses the cell.
export BlockTable.CellStoreAux8(&self, c: &cage.Cage, idx: u32, cell_size: u64, val: u8): bool {
    w := self.Aux8Word(c, idx, cell_size) else {
        return false
    }
    // relaxed; the owner's field-width write, published with the cell (O2)
    w.Store(val, atomic.Relaxed)
    return true
}

/// Sets `bits` in word 0's `aux8` by a 1-byte relaxed fetch-or in any live block, returning the old byte (a string's
/// lazily set flags); 0 when HV4 refuses the cell. A fetch-or never loses a concurrent writer's bit.
export BlockTable.CellFetchOrAux8(&self, c: &cage.Cage, idx: u32, cell_size: u64, bits: u8): u8 {
    w := self.Aux8Word(c, idx, cell_size) else {
        return 0
    }
    // relaxed; the flags are caches of the bytes' properties, each set once and never cleared
    return w.FetchOr(bits, atomic.Relaxed)
}

/// Word 0's `aux16` (bytes 6..7: a rope's depth, an object's `hash16`) by a 2-byte relaxed load in any live block; 0
/// when HV4 refuses the cell (O2, O5).
export BlockTable.CellLoadAux16(&self, c: &cage.Cage, idx: u32, cell_size: u64): u16 {
    addr := BlockCellFieldAddr(self, c, idx, cage.OffAux16, 2, cell_size) else {
        return 0
    }
    // relaxed; as CellCasAux16: hash16 is a cache, a rope's depth is written before publication (O2, O5)
    return RawAtomicU16(u64(addr)).Load(atomic.Relaxed)
}

/// Copy a sized, nonoverlapping cell during evacuation. The collector
/// already validated the source header to compute its layout. Validate
/// the destination once before initializing either header or payload.
export BlockTable.CopyEvacuated(
    &self, c: &cage.Cage, from_idx: u32, to: u32, header: &CellReader, bytes: u64, gc: u8,
): bool {
    src := header.Resize(bytes) else { return false }
    if src.addr != Trunc[uint](c.DecodeOffset(from_idx, 0)) { return false }
    dst := self.ReadCell(c, to, bytes) else { return false }
    gap := if dst.addr >= src.addr { dst.addr -% src.addr } else { src.addr -% dst.addr }
    if u64(gap) < bytes { return false }
    // relaxed, matching CellLoadAux16 while the collector owns this source.
    aux := RawAtomicU16(u64(src.addr) +% cage.OffAux16).Load(atomic.Relaxed)
    InitWord0At(dst.addr, src.U32(cage.OffShapeId), src.U8(cage.OffAux8), gc, aux)
    if bytes > cage.CellHeaderBytes {
        payload := self.ReaderBytes(&src, cage.CellHeaderBytes, bytes -% cage.CellHeaderBytes) else { return false }
        RawCopyBytes(u64(dst.addr) +% cage.CellHeaderBytes, payload)
    }
    return true
}

/// Install a forwarding pointer while the collector owns the source
/// header. The shape field is published before the forwarded bit (O6).
export CellReader.PublishForward(&self, to: u32): bool {
    if self.size < cage.CellHeaderBytes || to == 0 { return false }
    StoreAtomicU32(self.addr, to, true)
    // relaxed, matching CellFetchOrGc after the shape field release store.
    _ = RawAtomicU8(u64(self.addr) +% cage.OffGc).FetchOr(cage.GcForwarded, atomic.Relaxed)
    return true
}
