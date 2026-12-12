// Why: Defines the `oct_tool_ci` package manifest for the Octavian CI runner and verification toolset.
// What: Package `oct_tool_ci` with binary `oct_ci` rooted at `main`.
// How: Combines the `linux`, `soak`, and `main` modules using only the Mk standard library.

const Package = pkg.Package(
    name: "oct_tool_ci",
    bins: [
        pkg.Bin(name: "oct_ci", root: "main", subsystem: "console"),
    ],
    mk: "0.11",
)
