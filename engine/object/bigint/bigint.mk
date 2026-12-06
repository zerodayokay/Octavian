// Why: JavaScript BigInt values are immutable arbitrary-precision integers stored as variable-sized heap cells.
// What: FormBigInt, FlagNegative, OffLimbCount, OffLimbs, HeaderBytes, CellSize, BigIntError (BigIntTooBig, BigIntDivideByZero), RegisterTypes, Cells, CellsOf, NewBigInt, and Layer.
// How: a BigInt cell stores sign in aux8 bit 0, normalized u32 limb count at byte 8, and little-endian u64 limbs from byte 16; NewBigInt strips leading zeros and keeps zero positive.

import cell
import elements
import oct_heap.cage
import oct_heap.trusted
import oct_platform.vm
import oct_platform.wide
import tuning

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + cell.Layer() + wide.Layer()
}

// The BigInt cell layout:
//
//   byte 0   word 0: shape id 137 (`cell.InstanceInternalBigInt`), `aux8` bit 0 the sign (1: negative), the gc
//            byte, `aux16` 0
//   byte 8   word 1 low: the limb count n (u32)
//   byte 12  word 1 high: 0
//   byte 16  the magnitude, n 64-bit limbs, least significant first
//
// The cell is 16 + 8n bytes. The magnitude is normalized: its top limb is never 0, so zero has no limbs, and zero is
// positive. BigInts are immutable: every operation makes a new cell (BG1), here through `NewBigInt` alone, which checks
// BG2's limit before it allocates.

/// A BigInt cell's shape id: its internal instance type.
export const FormBigInt: u32 = u32(cell.InstanceInternalBigInt)

/// `aux8` bit 0: the BigInt is negative (BG1).
export const FlagNegative: u8 = 1

/// Word 1 low: the limb count, a raw u32.
export const OffLimbCount: u64 = 8

/// Word 1 high: always 0.
export const OffLimbCountHigh: u64 = 12

/// The first limb.
export const OffLimbs: u64 = 16

/// The size of a BigInt with no limbs, zero, and of every BigInt's header.
export const HeaderBytes: u64 = 16

/// The size of a BigInt cell of `n` limbs, in u64 so no count wraps it (CS20).
export CellSize(n: u64): u64 {
    return HeaderBytes +% (n << 3)
}

/// A result past BG2's limit of `tuning.BigIntMaxLimbs` limbs: the caller throws a RangeError, before anything was
/// allocated.
export error BigIntTooBig

/// A division or remainder by zero (ECMA-262 6.1.6.2.5 step 1, 6.1.6.2.6 step 1): the caller throws a RangeError.
export error BigIntDivideByZero

/// The errors a BigInt operation returns.
export type BigIntError = OutOfMemory | BigIntTooBig | BigIntDivideByZero

/// Registers the BigInt row in `tbl`, which this module owns: one raw fixed word (word 1) and a variable part
/// of 8-byte raw limbs counted by the u32 at byte 8. It replaces `oct_object.cell`'s fixed-size row.
export RegisterTypes(tbl: mut trusted.InstanceTypeTable): vm.Error!void {
    raw := trusted.FieldKindRaw
    try tbl.Register(cell.InternalVarLayout(cell.InstanceInternalBigInt, 1, [raw, 0, 0, 0, 0, 0, 0, 0], 0, OffLimbCount, 8, trusted.VarRaw))
}

/// What a read of BigInt cells needs: the cage and the block table whose checked accessors reach every live block.
export plain view struct Cells {
    /// The object cage the cells live in.
    export c: &cage.Cage
    /// The block descriptors behind the checked cell accessors (HV4).
    export bt: &trusted.BlockTable
}

/// The read view of heap `h`.
export CellsOf(h: &elements.ObjectHeap): Cells from h {
    return Cells(c: h.Cage(), bt: h.Blocks())
}

/// True for a BigInt cell.
export Cells.IsBigInt(&self, idx: u32): bool {
    return self.bt.CellLoadShapeId(self.c, idx, HeaderBytes) == FormBigInt
}

/// The limb count of BigInt `idx`, zero-extended (CS20).
export Cells.LimbCount(&self, idx: u32): u64 {
    return u64(self.bt.CellLoadRef32(self.c, idx, HeaderBytes, OffLimbCount))
}

/// True when BigInt `idx` is negative.
export Cells.IsNegative(&self, idx: u32): bool {
    return (self.bt.CellLoadAux8(self.c, idx, HeaderBytes) & FlagNegative) != 0
}

/// Limb `i` of BigInt `idx` of `n` limbs, for `i < n`.
export Cells.Limb(&self, idx: u32, n: u64, i: u64): u64 {
    return self.bt.CellLoadValue(self.c, idx, CellSize(n), OffLimbs +% (i << 3))
}

/// Makes the BigInt `-mag` (when `negative`) or `mag`, normalized: leading zero limbs are dropped and zero is positive
/// (BG1). BG2's limit is checked on the normalized length before anything is allocated. Takes no raw word: `mag` is
/// the caller's scratch, so nothing the allocation could move is live across it.
export NewBigInt(h: mut elements.ObjectHeap, negative: bool, mag: []u64): BigIntError!u32 {
    n := NormLen(mag)
    idx := try AllocBigInt(mut *h, negative && n > 0, Cast[u64](n))
    WriteLimbs(&*h, idx, Cast[u64](n), mag[0..n])
    return idx
}

/// The one allocation of a BigInt cell (BG2): fails with BigIntTooBig, allocating nothing, past the limit; otherwise a
/// cell of `n` limbs with its header written, whose limbs the caller writes before the next safepoint (AL1).
AllocBigInt(h: mut elements.ObjectHeap, negative: bool, n: u64): BigIntError!u32 {
    if n > tuning.BigIntMaxLimbs {
        fail BigIntTooBig
    }
    size := CellSize(n)
    sign: u8 = if negative { FlagNegative } else { 0 }
    idx := h.Alloc(size, FormBigInt, sign) else {
        fail OutOfMemory
    }
    _ = h.StoreRaw32(idx, size, OffLimbCount, Trunc[u32](n))
    _ = h.StoreRaw32(idx, size, OffLimbCountHigh, 0)
    return idx
}
