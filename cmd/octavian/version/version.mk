// Stamped from MK_VERSION by oct_ci stamp. Do not edit by hand.

/// Pinned Mk compiler commit hash from MK_VERSION.
export const MkCommit: str = "dd366dddfaf1ce684e610a93e37f6ff106c6b503"

/// Pinned Mk executable IDs for native Windows and Linux builds.
export const MkBuild: str = if Target.os == Os.Linux { "cc1282b5e0eeb8cb" } else { "0d15def34b354175" }
