// Why: Defines the `oct_tool_bench` package manifest for the benchmark harness and static instruction counter.
// What: Package `oct_tool_bench` with binary `oct_bench` rooted at `main`.
// How: Combines the `record`, `count`, and `main` modules using only the Mk standard library.

const Package = pkg.Package(
    name: "oct_tool_bench",
    bins: [
        pkg.Bin(name: "oct_bench", root: "main", subsystem: "console"),
    ],
    mk: "0.11",
)
