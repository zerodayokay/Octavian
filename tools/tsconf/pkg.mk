// Why: Defines the `oct_tool_tsconf` package manifest for the TypeScript/TSX/Lumen frontend conformance runner.
// What: Package `oct_tool_tsconf` with console binary `oct_tsconf` and dependency on `oct_front`.
// How: Links `oct_front` to exercise Prism TS/TSX parsing/lowering, Lumen compilation, and bytecode verification.

const Package = pkg.Package(
    name: "oct_tool_tsconf",
    bins: [
        pkg.Bin(name: "oct_tsconf", root: "main", subsystem: "console"),
    ],
    deps: [
        pkg.Dep(name: "oct_front", path: "../../engine/front"),
    ],
    mk: "0.11",
)
