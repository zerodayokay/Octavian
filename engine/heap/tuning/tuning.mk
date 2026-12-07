// oct_heap's tuning constants . Every number here is a target (AGENTS.md rule 12), not a measurement.

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1
}

/// NU1: a new agent's nursery, in 32 KiB blocks (2 MiB; blocks are acquired lazily by `Nursery.Refill`).
export const NurseryStartBlocks: u32 = 64

/// NU1: the default nursery size the adaptation grows toward (2 MiB).
export const NurseryDefaultBlocks: u32 = 64

/// NU1: the least nursery size.
export const NurseryMinBlocks: u32 = 8

/// NU1: the largest nursery size (16 MiB, NU5's cap).
export const NurseryMaxBlocks: u32 = 512

/// NU1: a collection whose survivors exceed this per-mille of the nursery's bytes doubles the nursery (10%).
export const NurseryGrowSurvivalPerMille: u64 = 100

/// NU1: a collection whose survivors stay under this per-mille of a nursery past its default halves it (1%).
export const NurseryShrinkSurvivalPerMille: u64 = 10

/// 's overflow cap: an allocation reached from Mk code keeps taking fresh nursery blocks past the capacity until the
/// nursery holds this many times its capacity; past it, small and medium cells go to old space until the frame loop
/// collects (02 AL3).
export const NurseryOverflowFactor: u32 = 2

/// HV2's `gc-every-n`: the allocations between two forced nursery collections.
export const GcEveryNAllocations: u32 = 64

/// / L6-26 (04-agents.md 14.3, A31's one exception): when true, routes `oct_heap.shared_mem`'s 32-bit
/// accessors through `Atomic[u32]` as the baseline for L6-26's 1.5x measurement alone; the shipping default is
/// `false` ('s assembly stubs).
export const SharedMemUseAtomicBaseline: bool = false
