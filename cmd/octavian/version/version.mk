// Why: Holds the pinned Mk compiler commit and build identifiers embedded into shell `--version` output and dependency checks.
// What: `MkCommit` and `MkBuild`.
// How: Stamped automatically from `MK_VERSION` by `oct_ci stamp` rather than edited by hand.

/// Pinned Mk compiler commit hash from MK_VERSION.
export const MkCommit: str = "84c7eaf7397e426f4c0c2b9046c6b21def4a1257"

/// Pinned Mk compiler build identifier from MK_VERSION.
export const MkBuild: str = "2eb32da2595a6cce"
