// Why: verifies consistency invariants among nursery size bounds, survival thresholds, and GC testing interval constants.
// What: test checking power-of-two ordering of nursery block constants, survival per-mille bounds, and `SharedMemUseAtomicBaseline`.
// How: asserts compile-time constant invariants directly.

test "tuning: NU1's start, default and bounds are ordered powers of two; gc-every-n's interval is positive" {
    Assert(NurseryMinBlocks <= NurseryStartBlocks && NurseryStartBlocks <= NurseryDefaultBlocks && NurseryDefaultBlocks <= NurseryMaxBlocks)
    for b in [NurseryMinBlocks, NurseryStartBlocks, NurseryDefaultBlocks, NurseryMaxBlocks] {
        Assert(b != 0 && (b & (b - 1)) == 0)
    }
    Assert(NurseryShrinkSurvivalPerMille < NurseryGrowSurvivalPerMille && NurseryGrowSurvivalPerMille <= 1000)
    Assert(GcEveryNAllocations > 1 && Layer() == 1)
    Assert(!SharedMemUseAtomicBaseline)
}
