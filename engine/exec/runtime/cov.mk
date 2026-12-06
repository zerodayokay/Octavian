// Why: semantic-coverage builds track which slow runtime paths and bytecode arms execute
// while keeping shipping builds at minimal branch overhead.
// What: CovRuntimeBase, CovGetNamed through CovEnd constants, and RayRt.Cov.
// How: reserves runtime coverage IDs above Spectrum's generated range and invokes RayRt.Cov
// at slow-path entry points.

import oct_heap.cx

/// The runtime's first coverage id.
export const CovRuntimeBase: u32 = 4096

// The coverage ids of this module's slow functions, one each (17 6.2's "each runtime slow path").
/// The generic named get's coverage id (`base[atom]`).
export const CovGetNamed: u32 = CovRuntimeBase + 0
/// The generic keyed get's coverage id (`base[key]`).
export const CovGetKeyed: u32 = CovRuntimeBase + 1
/// The generic named set's coverage id (`base[atom] = v`).
export const CovSetNamed: u32 = CovRuntimeBase + 2
/// The generic keyed set's coverage id (`base[key] = v`).
export const CovSetKeyed: u32 = CovRuntimeBase + 3
/// The generic keyed define's coverage id (a data property by key, as a literal makes).
export const CovDefineKeyed: u32 = CovRuntimeBase + 4
/// The generic named define's coverage id (a data property by atom).
export const CovDefineNamed: u32 = CovRuntimeBase + 5
/// The generic named delete's coverage id (`delete base[atom]`).
export const CovDeleteNamed: u32 = CovRuntimeBase + 6
/// The generic keyed delete's coverage id (`delete base[key]`).
export const CovDeleteKeyed: u32 = CovRuntimeBase + 7
/// The generic keyed has's coverage id (`key in obj`).
export const CovHasKeyed: u32 = CovRuntimeBase + 8
/// Call's coverage id (7.3.13 through `Invoke`).
export const CovCall: u32 = CovRuntimeBase + 9
/// Construct's coverage id (7.3.14 through `Invoke`).
export const CovConstruct: u32 = CovRuntimeBase + 10

/// One past the last runtime coverage id: the coverage table's size in bytes.
export const CovEnd: u32 = CovRuntimeBase + 11

/// Marks coverage id `id` for the agent of `c` (17 6.2): one byte store into the table whose address the cluster's
/// hooks block's `coverage` field holds, after a load of that field and a branch; nothing when the field is
/// `trusted.NoCoverage`, as `octavian` leaves it, so a shipping slow path pays one untaken branch. Called on slow
/// paths and by the coverage Ray table only, never by `octavian`'s arms.
/// OCT: stub until the hooks block is reachable from a running agent's Cx and a perimeter accessor stores a byte
/// into the coverage table; coverage is off in shipping builds.
export RayRt.Cov(c: &cx.Cx, id: u32) {
    _ = c
    _ = id
}
