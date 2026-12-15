// Stamped from MK_VERSION by oct_ci stamp. Do not edit by hand.

/// Pinned Mk compiler commit hash from MK_VERSION.
export const MkCommit: str = "71112e7724eab13f06d63f8b284c9c8c380a7460"

/// Pinned Mk executable IDs for native Windows, Linux, and macOS builds.
export const MkBuild: str = if Target.os == Os.Linux { "69612541d13b18e1" } else if Target.os == Os.Macos { "eabac54569a6b722" } else { "f539ced4feb3f6c0" }
