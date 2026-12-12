// Why: Defines the `oct_tool_lint` package manifest for the Octavian workspace standards linter.
// What: Package `oct_tool_lint` with console binary `oct_lint` rooted at `main`.
// How: Declares a standalone pure-Mk package using only the standard library.

const Package = pkg.Package(
    name: "oct_tool_lint",
    bins: [
        pkg.Bin(name: "oct_lint", root: "main", subsystem: "console"),
    ],
    mk: "0.11",
)
