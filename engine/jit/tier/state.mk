// Why: agents and functions need shared policy configuration and lock-free per-function tiering state.
//
// What: TierOptions (TierConfig), TierMaskGlint, TierOptions.Default, TierOptions.WithSpectreIndexMask,
// TierState (New, TierHotness, TierGlintFailures, TierFinishGlint), and TierCompileRequest.
//
// How: TierState packs a relaxed atomic hotness counter with a packed atomic byte whose low bit
// claims one pending Glint compile and whose upper bits count failed attempts.

import std.atomic
import tuning

/// The per-agent Glint policy. Ray is always available; the cluster's immutable lockdown takes precedence.
export struct TierOptions {
    export tier_mask: u32
    export lockdown: bool
    /// Spectre v1 bounds-check index masking in Glint and Helios (default false).
    export spectre_index_mask: bool
}

/// Alias for callers that refer to the tier policy as `TierConfig`.
export type TierConfig = TierOptions

/// Permit the Ray-to-Glint transition. A zero mask selects Ray alone.
export const TierMaskGlint: u32 = 1

/// Normal policy allows the Ray-to-Glint transition with Spectre index masking disabled by default.
export TierOptions.Default(): TierOptions {
    return TierOptions(tier_mask: TierMaskGlint, lockdown: false, spectre_index_mask: false)
}

/// Returns a copy of `self` with `spectre_index_mask` set to `enabled`.
export TierOptions.WithSpectreIndexMask(self, enabled: bool): TierOptions {
    return TierOptions(tier_mask: self.tier_mask, lockdown: self.lockdown, spectre_index_mask: enabled)
}

/// One function's shared policy state. The owner lends the same instance for every check of that function.
export view struct TierState {
    hotness: atomic.Atomic[u64]
    // Bit 0 is the pending job. The upper bits hold the number of failed attempts.
    glint: atomic.Atomic[u8]
}

/// An empty per-function state. Ownership, exact-index lookup and the retirement epoch are caller duties.
export TierState.New(): TierState {
    return TierState(hotness: atomic.Atomic[u64].New(0), glint: atomic.Atomic[u8].New(0))
}

/// Total budget units charged by this function's due checks.
export TierState.TierHotness(&self): u64 {
    // Relaxed: the sum publishes no other data.
    return self.hotness.Load(atomic.Relaxed)
}

/// Count of failed Glint attempts.
export TierState.TierGlintFailures(&self): u32 {
    // Relaxed: diagnostic count only.
    return u32(self.glint.Load(atomic.Relaxed) >> 1)
}

/// An in-agent Glint request. Keep it with its owning TierState and finish the request exactly once.
export struct TierCompileRequest {
    export function_index: u32
}

TierState.ClaimGlint(&self): bool {
    // Relaxed: compares the combined word before the CAS rechecks it.
    current := self.glint.Load(atomic.Relaxed)
    if (current & 1) != 0 || current >> 1 >= tuning.TierGlintFailureLimit {
        return false
    }
    // Acquire pairs with TierFinishGlint's release. The same CAS validates both the failure count and pending bit.
    return self.glint.CompareExchange(current, current | 1, atomic.Acquire, atomic.Relaxed).ok
}

/// Releases the Glint claim after the in-agent job finishes or is cancelled. Call once for the request issued
/// by TierOnBudget, on its own state. Cancellation uses false because no compile failed.
export TierState.TierFinishGlint(&self, failed: bool) {
    // Relaxed: only the agent with the pending claim writes this word until that claim clears.
    current := self.glint.Load(atomic.Relaxed)
    if (current & 1) == 0 {
        return
    }
    finished := (current & 0xFE) + if failed { 2 } else { 0 }
    // Release pairs with ClaimGlint's acquire after completing the job.
    self.glint.Store(finished, atomic.Release)
}
