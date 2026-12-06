// Why: tiering constants must remain positive and within the width of runtime slot and claim fields.
//
// What: unit test checking TierGlintThreshold, TierBudgetRefill, and TierGlintFailureLimit bounds.
//
// How: asserts positive thresholds and verifies refill fits u16 and failure limit fits 7-bit storage.

test "J03a countdown bounds fit the agent refill and claim fields" {
    Assert(TierGlintThreshold > 0 && TierBudgetRefill > 0 && TierBudgetRefill - 1 <= 0xFFFF)
    Assert(TierGlintFailureLimit > 0 && TierGlintFailureLimit <= 0x7F)
}
