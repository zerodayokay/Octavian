// Why: cross-thread access to an agent slot (pokes, inbox sends, deadlines) must synchronize safely against teardown and slot reuse without holding locks.
// What: Users64ClosedBit, Users64CountMask, Users32ClosedBit, Users32CountMask, UsersAcquireOutcome, UsersWord (and Step*/Release/Close/Reopen/TryAcquireWith/CloseAndDrainWith), plus AcquireUser32With, ReleaseUser32With, ReopenUsers32With, and CloseAndDrain32With.
// How: generic over oct_base.sync.Sync so production uses EngineSync while protocol simulators drive the exact same atomic state machine step by step.

import oct_base.sync
import std.atomic

// Generic cross-thread `users` count protocol over `oct_base.sync.Sync`.
// Parameterized by `S: sync.Sync` so the shipping engine instantiates it with `sync.EngineSync` and
// deterministic protocol simulators run the exact same code step by step.

/// Bit 63 of the 64-bit `users` word: set by teardown (`CloseWith`), cleared by spawn claim.
export const Users64ClosedBit: u64 = 0x8000_0000_0000_0000

/// Mask for the 63-bit active cross-thread user count in `Users64`.
export const Users64CountMask: u64 = 0x7FFF_FFFF_FFFF_FFFF

/// Bit 31 of the 32-bit `users` word (mirroring `trusted.AgentGate`).
export const Users32ClosedBit: u32 = 0x8000_0000

/// Mask for the 31-bit active cross-thread user count in `Users32`.
export const Users32CountMask: u32 = 0x7FFF_FFFF

/// Result of one non-blocking single-step try in the generic acquire state machine.
export enum UsersAcquireOutcome {
    /// Need to retry from load because another actor modified `users`.
    Retry
    /// Cross-thread reservation acquired while `signifier == expected_sig` and `closed == 0`.
    Acquired
    /// Slot is closed or `signifier != expected_sig`.
    Closed
}

/// Generic pair of `(users, signifier)` atomics, zero `unsafe`.
export view struct UsersWord {
    count_and_closed: atomic.Atomic[u64]
    signifier: atomic.Atomic[u64]
}

/// Constructs an initial closed/free `UsersWord` (`signifier == 0`, `count_and_closed == 0`).
export UsersWord.New(): UsersWord {
    return UsersWord(
        count_and_closed: atomic.Atomic[u64].New(0),
        signifier: atomic.Atomic[u64].New(0),
    )
}

/// Step 1 of A24 acquire: loads `users` with `Acquire` ordering (1 shared-memory op).
export UsersWord.StepLoadUsers[S: sync.Sync](&self, s: mut S): u64 {
    // acquire; pairs with AcqRel RMWs in release, close, and reopen
    return sync.Load(mut *s, &self.count_and_closed, atomic.Acquire)
}

/// Reads the current `signifier` with `Acquire` ordering (1 shared-memory op).
export UsersWord.StepLoadSignifier[S: sync.Sync](&self, s: mut S): u64 {
    // acquire; pairs with Release publish and AcqRel clear of signifier
    return sync.Load(mut *s, &self.signifier, atomic.Acquire)
}

/// Step 2 of A24 acquire: attempts one CAS `expected -> expected + 1` (1 shared-memory op).
/// Caller checks `(expected & Users64ClosedBit) == 0` and `(expected & Users64CountMask) < Users64CountMask` first.
export UsersWord.StepTryInc[S: sync.Sync](&self, s: mut S, expected: u64): (ok: bool, value: u64) {
    // acq_rel/acquire; pairs with CloseWith fetch-or and ReleaseWith fetch-sub
    return sync.CompareExchange(mut *s, &self.count_and_closed, expected, expected +% 1, atomic.AcqRel, atomic.Acquire)
}

/// Decrements active user count by 1 via atomic `FetchSub` (`AcqRel`, 1 shared-memory op).
export UsersWord.ReleaseWith[S: sync.Sync](&self, s: mut S): u64 {
    // acq_rel; pairs with StepLoadUsers Acquire in CloseAndDrainWith
    return sync.FetchSub(mut *s, &self.count_and_closed, 1, atomic.AcqRel)
}

/// Sets `Users64ClosedBit` in teardown step 3 via atomic `FetchOr` (`AcqRel`, 1 shared-memory op).
export UsersWord.CloseWith[S: sync.Sync](&self, s: mut S): u64 {
    // acq_rel; pairs with StepLoadUsers Acquire and StepTryInc in TryAcquireWith
    return sync.FetchOr(mut *s, &self.count_and_closed, Users64ClosedBit, atomic.AcqRel)
}

/// Reopens `users` for a newly claimed slot via RMW `FetchAnd(Users64CountMask)` (`AcqRel`), clearing the closed
/// bit while preserving any concurrently incremented count in the RMW chain.
export UsersWord.ReopenWith[S: sync.Sync](&self, s: mut S): u64 {
    // acq_rel; pairs with StepLoadUsers Acquire in TryAcquireWith
    return sync.FetchAnd(mut *s, &self.count_and_closed, Users64CountMask, atomic.AcqRel)
}

/// Publishes the new occupant's signifier with `Release` ordering.
export UsersWord.PublishSignifierWith[S: sync.Sync](&self, s: mut S, sig: u64) {
    // release; pairs with Acquire loads in StepLoadSignifier / TryAcquireWith
    sync.Store(mut *s, &self.signifier, sig, atomic.Release)
}

/// Atomically clears `signifier` from `expected_sig` to `0` (`AcqRel`/`Acquire`) during slot reclamation.
export UsersWord.ClearSignifierWith[S: sync.Sync](&self, s: mut S, expected_sig: u64): bool {
    if expected_sig == 0 {
        return false
    }
    // acq_rel/acquire; pairs with StepLoadSignifier Acquire on concurrent slot reuse
    return sync.CompareExchange(mut *s, &self.signifier, expected_sig, 0, atomic.AcqRel, atomic.Acquire).ok
}

/// True when `count == 0` in the loaded `users` word (`Acquire`, 1 shared-memory op).
export UsersWord.IsDrainedWith[S: sync.Sync](&self, s: mut S): bool {
    w := self.StepLoadUsers(mut *s)
    return (w & Users64CountMask) == 0
}

/// True when `Users64ClosedBit` is set (`Acquire`).
export UsersWord.IsClosedWith[S: sync.Sync](&self, s: mut S): bool {
    w := self.StepLoadUsers(mut *s)
    return (w & Users64ClosedBit) != 0
}

/// Acquires a cross-thread user count on `self` when `closed` is clear and `signifier == expected_sig`.
/// Re-checks `signifier` after incrementing so concurrent slot reuse is caught and rolled back cleanly.
export UsersWord.TryAcquireWith[S: sync.Sync](&self, s: mut S, expected_sig: u64): bool {
    if expected_sig == 0 {
        return false
    }
    for {
        cur := self.StepLoadUsers(mut *s)
        if (cur & Users64ClosedBit) != 0 {
            return false
        }
        if (cur & Users64CountMask) >= Users64CountMask {
            return false
        }
        if self.StepLoadSignifier(mut *s) != expected_sig {
            return false
        }
        cas := self.StepTryInc(mut *s, cur)
        if cas.ok {
            // Re-verify signifier after increment: catches reuse racing between initial check and CAS.
            if self.StepLoadSignifier(mut *s) != expected_sig {
                _ = self.ReleaseWith(mut *s)
                return false
            }
            return true
        }
    }
}

/// Teardown step 3: sets `closed` bit and spins with `atomic.Pause()` until active users drain to 0.
export UsersWord.CloseAndDrainWith[S: sync.Sync](&self, s: mut S) {
    _ = self.CloseWith(mut *s)
    for !self.IsDrainedWith(mut *s) {
        atomic.Pause()
    }
}

/// Generic 32-bit `users` acquire matching `trusted.AgentGate`'s 32-bit word.
export AcquireUser32With[S: sync.Sync](
    s: mut S,
    users: &atomic.Atomic[u32],
    signifier: &atomic.Atomic[u64],
    expected_sig: u64,
): bool {
    if expected_sig == 0 {
        return false
    }
    for {
        // acquire; pairs with AcqRel RMWs in release/close/reopen
        cur := sync.Load32(mut *s, users, atomic.Acquire)
        if (cur & Users32ClosedBit) != 0 || (cur & Users32CountMask) >= Users32CountMask {
            return false
        }
        // acquire; pairs with Release signifier store at spawn
        if sync.Load(mut *s, signifier, atomic.Acquire) != expected_sig {
            return false
        }
        // acq_rel/acquire; pairs with Acquire Load32 in AcquireUser32With and CloseAndDrain32With
        cas := sync.CompareExchange32(mut *s, users, cur, cur +% 1, atomic.AcqRel, atomic.Acquire)
        if cas.ok {
            // acquire; pairs with Release signifier store at spawn
            if sync.Load(mut *s, signifier, atomic.Acquire) != expected_sig {
                // acq_rel; pairs with Acquire Load32 in CloseAndDrain32With
                _ = sync.FetchSub32(mut *s, users, 1, atomic.AcqRel)
                return false
            }
            return true
        }
    }
}

/// Releases one active user count on a 32-bit `users` word (`AcqRel`).
export ReleaseUser32With[S: sync.Sync](s: mut S, users: &atomic.Atomic[u32]): u32 {
    // acq_rel; pairs with Acquire Load32 in CloseAndDrain32With
    return sync.FetchSub32(mut *s, users, 1, atomic.AcqRel)
}

/// Reopens a 32-bit `users` word via RMW `FetchAnd32(Users32CountMask)` (`AcqRel`), clearing closed only.
export ReopenUsers32With[S: sync.Sync](s: mut S, users: &atomic.Atomic[u32]): u32 {
    // acq_rel; pairs with Acquire Load32 in AcquireUser32With
    return sync.FetchAnd32(mut *s, users, Users32CountMask, atomic.AcqRel)
}

/// Sets `Users32ClosedBit` via `FetchOr32` (`AcqRel`) and spins until active count reaches 0.
export CloseAndDrain32With[S: sync.Sync](s: mut S, users: &atomic.Atomic[u32]) {
    // acq_rel; pairs with Acquire Load32 in AcquireUser32With
    _ = sync.FetchOr32(mut *s, users, Users32ClosedBit, atomic.AcqRel)
    for {
        // acquire; pairs with ReleaseUser32With FetchSub32
        if (sync.Load32(mut *s, users, atomic.Acquire) & Users32CountMask) == 0 {
            return
        }
        atomic.Pause()
    }
}
