// Why: Defines the `oct_tool_cagetest` package manifest for the pointer-cage and corruption isolation runner.
// What: Package `oct_tool_cagetest` with binary `oct_cagetest` rooted at `main`.
// How: Uses only the Mk standard library to drive subprocess cage-isolation tests against built engine binaries.

const Package = pkg.Package(
    name: "oct_tool_cagetest",
    bins: [
        pkg.Bin(name: "oct_cagetest", root: "main", subsystem: "console"),
    ],
    mk: "0.11",
)
