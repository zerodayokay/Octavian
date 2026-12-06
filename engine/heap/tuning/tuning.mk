// Why: heap policy defaults (nursery sizing, survival thresholds, overflow cap, and testing intervals) need one central home.
// What: `Layer`, `NurseryStartBlocks`, `NurseryDefaultBlocks`, `NurseryMinBlocks`, `NurseryMaxBlocks`, `NurseryGrowSurvivalPerMille`, `NurseryShrinkSurvivalPerMille`, `NurseryOverflowFactor`, `GcEveryNAllocations`, and `SharedMemUseAtomicBaseline`.
// How: exports target tuning constants used by Halo allocation, collection heuristics, and shared-memory dispatch.

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1
}

/// Initial nursery size for a new agent, in 32 KiB blocks.
export const NurseryStartBlocks: u32 = 8

/// Default nursery size the adaptive policy grows toward (1 MiB).
export const NurseryDefaultBlocks: u32 = 32

/// Minimum nursery size, in 32 KiB blocks.
export const NurseryMinBlocks: u32 = 8

/// Maximum nursery size, in 32 KiB blocks (16 MiB).
export const NurseryMaxBlocks: u32 = 512

/// Survival ratio (per-mille) above which a nursery collection doubles the nursery (10%).
export const NurseryGrowSurvivalPerMille: u64 = 100

/// Survival ratio (per-mille) below which a nursery past default halves its size (1%).
export const NurseryShrinkSurvivalPerMille: u64 = 10

/// Nursery overflow cap: allocations reached from Mk code take fresh nursery blocks up to this multiple of
/// capacity before routing small and medium cells to old space until the frame loop collects.
export const NurseryOverflowFactor: u32 = 2

/// Number of allocations between two forced nursery collections in `gc-every-n` stress mode.
export const GcEveryNAllocations: u32 = 64

/// Comparison switch: when true, routes `oct_heap.shared_mem` 32-bit accessors through `Atomic[u32]`;
/// the shipping default is `false` (using `std.atomic.SharedBytes`).
export const SharedMemUseAtomicBaseline: bool = false
