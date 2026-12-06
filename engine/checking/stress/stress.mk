// Why: checking tools need a single registry mapping --stress=<name> flags to unique cx.stress bitmasks and hooks.
// What: Layer, CoarseCheckSentinel, CoarseChecksSlot, Stress* constants, StressBit, StressBits, StressOf, CheckingHooks, DefaultCheckingHooks, and CoarseCheckTag.
// How: assigns one distinct power-of-two bit per stress mode or hook and pairs it with the coarse checking sentinel.

import oct_exec.agents
import oct_heap.barrier
import oct_heap.halo
import oct_heap.verify
import oct_jit_verify = oct_jit.verify
import oct_object.shape

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + verify.Layer() + barrier.Layer() + halo.Layer() + oct_jit_verify.Layer() + agents.Layer() + shape.Layer()
}

/// Sentinel string compiled into coarse checking hooks.
/// Must be absent from shipping `octavian.exe` and present in `octavian_check.exe` and `octavian_fuzz.exe`.
export const CoarseCheckSentinel: str = "OCT_CHECKING_COARSE_SENTINEL_A05"

/// Non-zero opaque checks slot installed into cluster HooksBlock.checks by checking bins.
export const CoarseChecksSlot: uint = 0x4F43_5443_484B_0001

/// Stress bitmask: collect at every allocation; halo's branch.
export const StressGcEveryAlloc: u32 = halo.StressGcEveryAlloc

/// Stress bitmask: verify heap after every collection (HV1); halo names it, octavian runs it.
export const StressVerifyHeap: u32 = halo.StressVerifyHeap

// Heap stress modes: each bit is allocated here and read by the module that owns its branch,
// such as `barrier-slow` and `tiny-reserve` in `oct_heap.barrier`. Bits 5 to 7 are reserved for
// Prism `parse-<mode>` flags.

/// `gc-every-n`: collect at every Nth allocation, N drawn per run.
export const StressGcEveryN: u32 = halo.StressGcEveryN

/// `nursery-every-safepoint`: a nursery collection at every safepoint.
export const StressNurseryEverySafepoint: u32 = halo.StressNurseryEverySafepoint

/// `evacuate-all`: evacuate every movable cell at every collection.
export const StressEvacuateAll: u32 = halo.StressEvacuateAll

/// `marking-always`: old-space marking always running, so the barrier's SATB branch is always taken.
export const StressMarkingAlways: u32 = 1 << 14

/// `fail-alloc-n`: fail every Nth allocation (ML3).
export const StressFailAllocN: u32 = 1 << 17

/// `narrow-all`: narrow every eligible array at every pause (E6).
export const StressNarrowAll: u32 = 1 << 18

/// `ropes`: every concatenation a rope, nothing flattened until forced (T11).
export const StressRopes: u32 = 1 << 19

/// A mode or hook of `--stress=<name>` and its bit of `cx.stress` (7.2).
export struct StressBit {
    /// The mode's or hook's name.
    export name: str
    /// Its one bit of `cx.stress`.
    export bit: u32
}

/// Table of `cx.stress` bits mapping every `--stress=<name>` mode and hook to a single bit.
/// A new mode or hook owns its branch in the target module, and tests check that no two rows share a bit.
/// Includes `publish-all`, `private-into-public`, `agents-a24`, and `agents-a40`.
/// `private-into-public`, `reuse-tables` and `image-roundtrip` join with their tasks.
export const StressBits: []StressBit = [
    StressBit(name: "gc-every-alloc", bit: StressGcEveryAlloc),
    StressBit(name: "verify-heap", bit: StressVerifyHeap),
    StressBit(name: "gc-every-n", bit: StressGcEveryN),
    StressBit(name: "nursery-every-safepoint", bit: StressNurseryEverySafepoint),
    StressBit(name: "evacuate-all", bit: StressEvacuateAll),
    StressBit(name: "barrier-slow", bit: barrier.StressBarrierSlow),
    StressBit(name: "tiny-reserve", bit: barrier.StressTinyReserve),
    StressBit(name: "marking-always", bit: StressMarkingAlways),
    StressBit(name: "scavenge-delay", bit: halo.StressScavengeDelay),
    StressBit(name: "no-helpers", bit: halo.StressNoHelpers),
    StressBit(name: "fail-alloc-n", bit: StressFailAllocN),
    StressBit(name: "narrow-all", bit: StressNarrowAll),
    StressBit(name: "ropes", bit: StressRopes),
    StressBit(name: "shapes", bit: shape.StressShapes),
    StressBit(name: "agents-a21", bit: agents.StressAgentsA21),
    StressBit(name: "agents-a22", bit: agents.StressAgentsA22),
    StressBit(name: "agents-a24", bit: agents.StressAgentsA24),
    StressBit(name: "agents-a40", bit: agents.StressAgentsA40),
    StressBit(name: "poke-count", bit: agents.StressPokeCount),
    StressBit(name: "publish-all", bit: halo.StressPublishAll),
    StressBit(name: "private-into-public", bit: halo.StressPrivateIntoPublic),
]

/// The bit of the mode or hook `name`, or none for a name the table does not hold (: the shell then exits with the
/// usage status). The `octavian_check` root hands it to the shell, which links no checking module.
export StressOf(name: str): ?u32 {
    for row in StressBits {
        if row.name == name {
            return some(row.bit)
        }
    }
    return none
}

/// Coarse checking hooks bundle constructed only by checking bin roots (`octavian_check`, `octavian_fuzz`).
export struct CheckingHooks {
    /// Sentinel string identifying coarse checking hooks in the binary.
    export sentinel: str
    /// Opaque checks slot copied into each cluster's HooksBlock.checks.
    export checks_slot: uint
    /// Default stress bitmask installed on agent Cx.stress.
    export stress_mask: u32
}

/// Returns the default coarse checking hooks bundle for checking bins (`octavian_check`, `octavian_fuzz`).
export DefaultCheckingHooks(): CheckingHooks {
    return CheckingHooks(
        sentinel: CoarseCheckSentinel,
        checks_slot: CoarseChecksSlot,
        stress_mask: StressVerifyHeap,
    )
}

/// Returns the coarse-check sentinel string for diagnostics and binary verification.
export CoarseCheckTag(hooks: &CheckingHooks): str from hooks {
    return hooks.sentinel
}
