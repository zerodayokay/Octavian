// Why: Defines the `oct_tool_test262` package manifest for the Test262 conformance runner.
// What: Package `oct_tool_test262` with console binary `oct_test262` rooted at `main`.
// How: Declares a standalone pure-Mk package communicating with engine workers over JSON-lines stdio.

const Package = pkg.Package(
    name: "oct_tool_test262",
    bins: [
        pkg.Bin(name: "oct_test262", root: "main", subsystem: "console"),
    ],
    mk: "0.11",
)
