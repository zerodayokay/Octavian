// Why: BigInt arithmetic isolates cage byte transport behind one narrow cell-to-limb seam.
// What: Cells.LoadLimbs and WriteLimbs.
// How: reads limbs via BlockTable.CellBytes and writes fresh cells via CellWriteBytes in 512-byte chunks so only this file changes when direct word spans are added.

import elements

// The one seam between cells and limb slices (isolated here until `oct_heap.trusted` exposes a word span of a cell):
// a cell's limbs are reached only as bytes (`BlockTable.CellBytes`, `CellWriteBytes`), so an operation copies its
// operands into the caller's scratch and its result back, one pass each way. A word span turns the operand copy into a
// view and the result copy into a write in place; only this file changes then.

/// Bytes the result copy packs per `CellWriteBytes` call: one HV4 check per 64 limbs.
const PackBytes: int = 512

/// Copies BigInt `idx`'s `n` limbs (its `LimbCount`) into `out[0..n]`; false when HV4 refuses the cell's span.
export Cells.LoadLimbs(&self, idx: u32, n: u64, out: mut []u64): bool {
    bytes := self.bt.CellBytes(self.c, idx, CellSize(n), OffLimbs, n << 3) else {
        return false
    }
    dst := mut out[0..Cast[int](n)]
    for i in 0..dst.Len() {
        o := i * 8
        b := bytes[o..o + 8]
        dst[i] = u64(b[0]) | (u64(b[1]) << 8) | (u64(b[2]) << 16) | (u64(b[3]) << 24) | (u64(b[4]) << 32) | (u64(b[5]) << 40) | (u64(b[6]) << 48) | (u64(b[7]) << 56)
    }
    return true
}

/// Writes `limbs` (n of them) into fresh BigInt `idx` of `n` limbs (AL1: before the next safepoint, no barrier since
/// limbs are raw, BR4).
WriteLimbs(h: &elements.ObjectHeap, idx: u32, n: u64, limbs: []u64) {
    bt := h.Blocks()
    c := h.Cage()
    size := CellSize(n)
    var buf: [PackBytes]u8 = [0; PackBytes]
    var off := OffLimbs
    var i := 0
    for i < limbs.Len() {
        k := if limbs.Len() - i < PackBytes / 8 { limbs.Len() - i } else { PackBytes / 8 }
        for j in 0..k {
            w := limbs[i + j]
            o := j * 8
            for s in 0..8 {
                buf[o + s] = Trunc[u8](w >> (s * 8))
            }
        }
        _ = bt.CellWriteBytes(c, idx, size, off, buf[0..k * 8])
        off = off +% Cast[u64](k * 8)
        i += k
    }
}
