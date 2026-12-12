// Why: Defines the `oct_tool_fuzz` package manifest for the coverage-guided fuzz driver.
// What: Package `oct_tool_fuzz` with console binary `oct_fuzzdrive` rooted at `main`.
// How: Declares a standalone pure-Mk package with no external engine dependencies.

const Package = pkg.Package(
    name: "oct_tool_fuzz",
    bins: [
        pkg.Bin(name: "oct_fuzzdrive", root: "main", subsystem: "console"),
    ],
    mk: "0.11",
)
