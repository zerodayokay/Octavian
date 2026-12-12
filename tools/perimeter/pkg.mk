// Why: Defines the `oct_tool_perimeter` package manifest for the `unsafe`-perimeter auditor.
// What: Package `oct_tool_perimeter` with console binary `oct_perimeter` rooted at `main`.
// How: Declares a standalone pure-Mk package with no engine dependencies.

const Package = pkg.Package(
    name: "oct_tool_perimeter",
    bins: [
        pkg.Bin(name: "oct_perimeter", root: "main", subsystem: "console"),
    ],
    mk: "0.11",
)
