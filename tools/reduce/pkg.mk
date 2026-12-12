// Why: Defines the `oct_tool_reduce` package manifest for the JavaScript/TypeScript delta reducer.
// What: Package `oct_tool_reduce` with console binary `oct_reduce` rooted at `main`.
// How: Declares a standalone pure-Mk package with no engine dependencies.

const Package = pkg.Package(
    name: "oct_tool_reduce",
    bins: [
        pkg.Bin(name: "oct_reduce", root: "main", subsystem: "console"),
    ],
    mk: "0.11",
)
