// Why: Enforces the single-live-engine process guard and manages lazily created, reusable dedicated OS carrier `Io` handles.
// What: `TryAcquireEngine`, `ReleaseEngine`, `IsEngineAlive`, `CarrierKind`, and `CarrierTable` (`Acquire`).
// How: Uses a process-wide atomic CAS (`EngineAlive`) for single-engine exclusivity and a spinlock-protected `CarrierTable` so dedicated carriers created once are reused across sequential engine lifecycles.

import std.atomic
import std.runtime

// Process-wide one-engine guard atomic.
// 0 = no engine alive, 1 = an engine is currently alive.
var EngineAlive: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)

/// Attempts to claim the process-wide single-engine slot (0 -> 1).
/// Returns true if acquired, false if an engine is already alive.
export TryAcquireEngine(): bool {
    // acq_rel on success, acquire on failure; pairs with ReleaseEngine's release store.
    res := EngineAlive.CompareExchange(0, 1, atomic.AcqRel, atomic.Acquire)
    return res.ok
}

/// Releases the process-wide single-engine slot (1 -> 0) after the engine root task ends.
export ReleaseEngine() {
    // release; pairs with TryAcquireEngine's acquire/acq_rel.
    EngineAlive.Store(0, atomic.Release)
}

/// Returns true iff an engine is currently active in this process.
export IsEngineAlive(): bool {
    // acquire; pairs with ReleaseEngine's release store.
    return EngineAlive.Load(atomic.Acquire) != 0
}

/// Identifies a process-wide dedicated OS carrier slot.
export enum CarrierKind {
    Watchdog
    GcHelper0
    GcHelper1
    GcHelper2
    GcHelper3
    CompileWorker0
    CompileWorker1
    CompileWorker2
    CompileWorker3
}

/// Process-wide table of lazily created dedicated carriers' Io values.
export struct CarrierTable {
    slots: [9]?Io
}

// lock carrier table
var Carriers: Mutex[CarrierTable] = Mutex[CarrierTable].New(
    CarrierTable(slots: [none, none, none, none, none, none, none, none, none]),
)

CarrierIndex(kind: CarrierKind): int {
    return match kind {
        .Watchdog { 0 }
        .GcHelper0 { 1 }
        .GcHelper1 { 2 }
        .GcHelper2 { 3 }
        .GcHelper3 { 4 }
        .CompileWorker0 { 5 }
        .CompileWorker1 { 6 }
        .CompileWorker2 { 7 }
        .CompileWorker3 { 8 }
    }
}

/// Returns the process-wide dedicated carrier Io for `kind`, creating it once on the first call
/// and reusing it on all subsequent calls across engine lifecycles.
/// Precondition: caller passes a native Io (never a simulated std.sim Io).
export CarrierTable.Acquire(io: Io, kind: CarrierKind): Error!(ded: Io, created: bool) {
    var guard := Carriers.Lock(io) else {
        fail Unsupported
    }
    defer guard.Unlock()
    idx := CarrierIndex(kind)
    if existing := guard.Ref().slots[idx] {
        return (ded: existing, created: false)
    }
    ded := runtime.Dedicated(io)
    guard.Mut().slots[idx] = some(ded)
    return (ded: ded, created: true)
}
