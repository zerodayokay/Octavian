// Why: tier-up budgets count down in Ray and trigger feedback-table creation, quickening,
// and safepoint resumption when a function's budget expires or a loop polls.
// What: TierStep, TierRequests, OnBudgetInterim, RayRt.BudgetOut, and RayRt.BudgetOutIn.
// How: transitions functions through Cold, Counting, Table, and Quickened states while
// leaving functions with active debug copies untouched.

import oct_heap.trusted
import oct_heap.word
import tuning

/// A function's step at this tier, as its tier state gives it (03 2.7, 4.1.4): what its next spent budget asks for.
export enum TierStep {
    /// No budget has run out in any agent yet: the next one arms the first threshold.
    Cold
    /// Counting to the first threshold, whose end makes the feedback table (03 2.7).
    Counting
    /// The table exists; counting to the second threshold, whose end asks for a quickened copy (03 4.1.4).
    Table
    /// Quickened (or the quickener declined): no further step at this tier.
    Quickened
    /// The function has a debug copy: tier policy leaves it alone.
    Debug
}

/// Tier state queries and requests used by `OnBudgetInterim`.
/// Implementations supply per-function step state and feedback/quickening actions.
export interface TierRequests {
    /// The function's step: its tier state, or Debug while it has a debug copy.
    StepOf(&self, fn_index: u32): TierStep
    /// Moves the function's tier state to `next`, asking for what that step needs: Table asks `oct_exec.ic` for the
    /// feedback table (03 2.7, published by compare-and-swap so two agents make one), Quickened asks Ray's quickener
    /// (03 4.1.4); Counting only records that the first threshold is armed.
    Advance(mut self, fn_index: u32, next: TierStep)
}

/// `TierHooks.OnBudget` handler: function `fn_index`'s budget ran
/// out in the agent whose table lends `slot`. A first run-out arms the first threshold (a fresh entry reads 0, so the first
/// call takes it negative); past the first threshold it asks for the feedback table, past the next for
/// the quickener; then it resets the agent's counts, the budget to the next threshold and `quick_fails` with a new
/// copy. A function with a debug copy is left alone: no request, its budget refilled.
export OnBudgetInterim[R: TierRequests](slot: trusted.BudgetSlot, fn_index: u32, req: mut R) {
    if !slot.IsSome() {
        return
    }
    match req.StepOf(fn_index) {
        TierStep.Cold {
            req.Advance(fn_index, TierStep.Counting)
            slot.Reset(tuning.FeedbackThreshold, 0)
        }
        TierStep.Counting {
            req.Advance(fn_index, TierStep.Table)
            slot.Reset(tuning.QuickenThreshold, 0)
        }
        TierStep.Table {
            req.Advance(fn_index, TierStep.Quickened)
            slot.Reset(tuning.BudgetRefill, 0)
        }
        _ {
            // Quickened or Debug: nothing more at this tier; `quick_fails` keeps counting the copy's failures.
            slot.Reset(tuning.BudgetRefill, slot.Load().quick_fails)
        }
    }
}

/// Refill after a Ray function entry or a `Loop` spends its slot (03 4.1.5).
// OCT: the fixture route refills its checked slot until the production budget hook can borrow the agent's table.
export RayRt.BudgetOut(slot: trusted.BudgetSlot) {
    slot.Reset(tuning.BudgetRefill, slot.Load().quick_fails)
}

/// Live cluster budget-out handler: refills `slot` and notifies `env.tier.OnBudget` for tier-up tracking.
export RayRt.BudgetOutIn(env: mut Env, slot: trusted.BudgetSlot, fn_index: u32) {
    slot.Reset(tuning.BudgetRefill, slot.Load().quick_fails)
    if tier := env.tier {
        tier.OnBudget(mut *env.s.agent_cx, fn_index)
    }
}

/// Where Ray goes on after its `Loop` arm at `x` left the frame loop because an interrupt is pending:
/// the loop's header, as the back-edge would have gone. The top of `RunIn`'s loop has run the safepoint
/// by then, and Step's entry poll handles the pending bits before the header runs.
LoopPollAt(fp: u64, x: &Exited): Resume {
    return Resume(fp: fp, pc: x.ins.pc +% Trunc[u32](x.ins.operands[0].val), raise: word.Undefined)
}
