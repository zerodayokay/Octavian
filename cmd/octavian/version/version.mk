// Stamped from MK_VERSION by oct_ci stamp. Do not edit by hand.

/// Pinned Mk compiler commit hash from MK_VERSION.
export const MkCommit: str = "c20b527dbdcfff534ad53ce8b3353ee9a53fb949"

/// Pinned Mk executable IDs for native Windows and Linux builds.
export const MkBuild: str = if Target.os == Os.Linux { "bceea76cb4a6243f" } else { "25579efa62e33769" }
