// Why: Ray execution must turn exhausted budget slots into refill countdowns and Glint compile requests.
//
// What: TierBudgetInput, TierBudgetDecision (TierRefill), and TierOnBudget.
//
// How: TierOnBudget charges consumed budget units into shared TierState hotness, clamps the next
// refill to the remaining Glint threshold, and atomically claims one compile request when eligible.

import oct_heap.trusted
import std.atomic
import std.math
import tuning

/// A due check's function snapshot and previous stored countdown. A fresh slot has a previous refill of zero.
export struct TierBudgetInput {
    export function_index: u32
    export prior_refill: u16
    export function_kind: u8
    export has_debug_copy: bool
}

/// A Ray-to-Glint decision. Its refill is the countdown stored after installing the finished batch.
export view struct TierBudgetDecision {
    export request: ?TierCompileRequest
    export refill: i32
    slot: trusted.BudgetSlot
}

/// Applies the budget decision once after the in-agent batch drains, before the agent next spends this slot.
export TierBudgetDecision.TierRefill(&self) {
    self.slot.Reset(self.refill, self.slot.Load().quick_fails)
}

/// Charges and tests an exhausted checked slot.
/// The slot, current entry kind, previous refill and state must all name the same live function.
/// The owning agent calls this once per negative transition and applies the decision before its next spend.
export TierOnBudget(slot: trusted.BudgetSlot, input: &TierBudgetInput, options: &TierOptions, state: &TierState): ?TierBudgetDecision from slot {
    if !slot.IsSome() {
        return none
    }
    entry := slot.Load()
    if entry.budget >= 0 {
        return none
    }

    // Spend checks for a negative balance, so a stored countdown of n lasts n + 1 units.
    var decision := TierBudgetDecision(request: none, refill: tuning.TierBudgetRefill - 1, slot: slot)
    consumed := Trunc[u64](i64(input.prior_refill) - i64(entry.budget))
    // Relaxed: the counter publishes no other data. Compare the sum from this single shared add.
    hotness := state.hotness.FetchAdd(consumed, atomic.Relaxed) +% consumed
    if options.lockdown || (options.tier_mask & TierMaskGlint) == 0 || input.has_debug_copy || input.function_kind != trusted.CodeKindRay {
        return some(decision)
    }
    if hotness < tuning.TierGlintThreshold {
        units := math.Min(tuning.TierGlintThreshold - hotness, u64(tuning.TierBudgetRefill))
        decision.refill = Trunc[i32](units) - 1
    } else if state.ClaimGlint() {
        decision.request = some(TierCompileRequest(function_index: input.function_index))
    }
    return some(decision)
}
