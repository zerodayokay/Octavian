// Why: collectors and heap walks read multiple fields from each visited cell and need a single-check bounded reader instead of repeating descriptor lookups per field.
// What: CellReader, NoCellReader, BlockTable.ReadCell, and CellReader methods (Resize, U8, U32, Value).
// How: ReadCell performs one HV4 block-state and start-bit check and records the cell's address, remaining cage room, and clamped byte size; subsequent U8/U32/Value loads bounds-check against size and read atomically.

import cage
import oct_base.bits
import std.atomic
import word

/// A cell that passed HV4's check once: its address and the bytes from it to the end of the usable
/// cage, and the size its reader may read, always a multiple of 8. A heap walk validates each cell once and then reads
/// its fields through bounded relaxed loads, where `BlockTable.CellLoad*` would repeat the whole check per field (two
/// descriptor and bitmap reads, twice in non-Release builds); the walk also runs at image load in the shipping engine
/// and at image load in the shipping engine. The reader is valid while the cell's block stays committed: a walk at a safepoint or at
/// image load.
export struct CellReader {
    addr: uint
    room: u64
    size: u64
}

/// The reader of no cell: every load returns 0 or `word.Undefined`.
export const NoCellReader: CellReader = CellReader(addr: 0, room: 0, size: 0)

/// HV4's one check for the cell at `idx` with `cell_size` bytes (a live block, a start bit outside the nursery, the
/// cell inside the usable cage), in every build; none when it fails. Never asserts: the walk reports, it does not stop.
export BlockTable.ReadCell(&self, c: &cage.Cage, idx: u32, cell_size: u64): ?CellReader {
    // ValidExtent also covers the aligned header at offset zero. Take
    // the smaller of the two bounds before doing the shared HV4 check.
    usable := if self.obj_usable_size < c.ObjUsableSize() { self.obj_usable_size } else { c.ObjUsableSize() }
    if !ValidExtent(idx, cell_size, usable) || !self.LiveStart(idx) { return none }
    start := bits.CageOffset(idx)
    return some(CellReader(addr: Trunc[uint](c.DecodeOffset(idx, 0)), room: usable -% start, size: cell_size))
}

/// The same cell read as `cell_size` bytes, once the caller has bounded the cell by its block or its large run: only
/// the size and the cage bound are checked again; none when they fail.
export CellReader.Resize(&self, cell_size: u64): ?CellReader {
    if cell_size < cage.CellHeaderBytes || (cell_size & 7) != 0 || cell_size > self.room {
        return none
    }
    return some(CellReader(addr: self.addr, room: self.room, size: cell_size))
}

/// The byte at `off` (word 0's aux8 or gc byte), 0 past the cell.
export CellReader.U8(&self, off: u64): u8 {
    if off >= self.size {
        return 0
    }
    // acquire; pairs with the release fetch-or on the gc byte (O2, O3); aux8 is written before publication
    return RawAtomicU8(u64(self.addr) +% off).Load(atomic.Acquire)
}

/// The 4-byte field at `off` (word 0's shape id, a `ref32` or a raw count), 0 when misaligned or past the cell. The
/// size is a multiple of 8, so an aligned `off` below it leaves the field's 4 bytes inside the cell.
export CellReader.U32(&self, off: u64): u32 {
    if (off & 3) != 0 || off >= self.size {
        return 0
    }
    // relaxed; tear-free 4-byte field load, as BlockTable.CellLoadRef32
    return RawAtomicU32(u64(self.addr) +% off).Load(atomic.Relaxed)
}

/// The 8-byte value word at `off`, 8 or more (word 0 never; an object's word 1 is the caller's to avoid);
/// `word.Undefined` when misaligned or past the cell (an aligned `off` below the size leaves the word inside it).
export CellReader.Value(&self, off: u64): word.Value {
    if off < cage.CellHeaderBytes || (off & 7) != 0 || off >= self.size {
        return word.Undefined
    }
    // relaxed; tear-free 8-byte value load, as BlockTable.CellLoadValue (V5, OS5)
    return RawAtomicU64(u64(self.addr) +% off).Load(atomic.Relaxed)
}
