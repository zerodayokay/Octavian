// Why: Ray-to-Glint tiering needs centralized threshold, refill, and failure-cap constants.
//
// What: TierGlintThreshold, TierBudgetRefill, and TierGlintFailureLimit.
//
// How: defines compile-time constants sized to fit the packed budget refill and failure-count fields.

/// Target hotness in budget units from Ray to Glint.
export const TierGlintThreshold: u64 = 200

/// Target maximum refill in budget units between checks.
export const TierBudgetRefill: i32 = 1_000

/// Target failure count after which a function stays below Glint.
export const TierGlintFailureLimit: u8 = 2
