// Why: Ray feedback allocation and quickening need shared bytecode-budget thresholds so every agent advances tiers consistently.
// What: BudgetUnitBytes, FeedbackThresholdBytes, QuickenThresholdBytes, BudgetRefill, FeedbackThreshold, and QuickenThreshold.
// How: budgets count normalized bytecode units (a call spends 1 and a back-edge spends 1 + loop body bytes / 16)
// and reset to BudgetRefill once no further tier step applies.

/// The bytecode bytes one budget unit stands for (back-edge weight divisor).
export const BudgetUnitBytes: i32 = 16

/// The first threshold: a function's feedback table is made once about 1 KiB of its bytecode runs in an agent.
export const FeedbackThresholdBytes: i32 = 1024

/// The second threshold: Ray's quickener is asked for a copy once about 4 KiB more runs after the feedback table is made.
export const QuickenThresholdBytes: i32 = 4096

/// The budget an agent's entry is reset to once its function has no further step at this tier, so every agent checks
/// in regularly.
export const BudgetRefill: i32 = 1000

/// FeedbackThresholdBytes in budget units.
export const FeedbackThreshold: i32 = FeedbackThresholdBytes / BudgetUnitBytes

/// QuickenThresholdBytes in budget units.
export const QuickenThreshold: i32 = QuickenThresholdBytes / BudgetUnitBytes
