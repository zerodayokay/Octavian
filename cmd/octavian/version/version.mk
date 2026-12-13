// Stamped from MK_VERSION by oct_ci stamp. Do not edit by hand.

/// Pinned Mk compiler commit hash from MK_VERSION.
export const MkCommit: str = "fc139dede466529e56e885d3c5eee6da1bd83dea"

/// Pinned Mk executable IDs for native Windows and Linux builds.
export const MkBuild: str = if Target.os == Os.Linux { "121489580c1a03a7" } else { "6502a3260fb70b60" }
