// Why: the heap verifier needs an object-side invariant check for BigInt cells during heap walks.
// What: VerifyOk, VerifyFailBG1, VerifyFailBG2, and CheckBigIntCell.
// How: reads the cell's header and limbs via checked cage spans to verify limb count <= BigIntMaxLimbs, non-zero top limb, and non-negative zero.

import oct_heap.cage
import oct_heap.trusted
import tuning

// BG1's normalization check for heap verification (HV1): returns 0 when the cell passes, else the
// code of the invariant it breaks, in `elements.CheckElementsCell`'s signature so `octavian`'s `check_object` composes it
// through `trusted.VerifyCheckCell`.

/// Check passed.
export const VerifyOk: u32 = 0

/// BG1: a BigInt's top limb is 0 (not normalized), or zero is negative.
export const VerifyFailBG1: u32 = 0xB601

/// BG2: a BigInt has more than `tuning.BigIntMaxLimbs` limbs.
export const VerifyFailBG2: u32 = 0xB602

/// Heap-verifier entry for cell `cell` (BG1, BG2): a BigInt's count is within the limit, its top limb is nonzero and a
/// BigInt with no limbs is positive; every other cell passes here. O(1): the header and one limb.
export CheckBigIntCell(c: &cage.Cage, bt: &trusted.BlockTable, cell: u32): u32 {
    if bt.CellLoadShapeId(c, cell, HeaderBytes) != FormBigInt {
        return VerifyOk
    }
    n := u64(bt.CellLoadRef32(c, cell, HeaderBytes, OffLimbCount))
    if n > tuning.BigIntMaxLimbs {
        return VerifyFailBG2
    }
    if n == 0 {
        negative := (bt.CellLoadAux8(c, cell, HeaderBytes) & FlagNegative) != 0
        return if negative { VerifyFailBG1 } else { VerifyOk }
    }
    top := bt.CellLoadValue(c, cell, CellSize(n), OffLimbs +% ((n -% 1) << 3))
    return if top == 0 { VerifyFailBG1 } else { VerifyOk }
}
