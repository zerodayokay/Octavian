// Why: Defines the `oct_tool_protosim` package manifest for the concurrency protocol simulator and model-checker runner.
// What: Package `oct_tool_protosim` with console binary `oct_protosim` depending on `oct_base`, `oct_heap`, and `oct_exec`.
// How: Links the engine's own protocol modules so simulations drive real shared-memory synchronization code.

const Package = pkg.Package(
    name: "oct_tool_protosim",
    bins: [
        pkg.Bin(name: "oct_protosim", root: "main", subsystem: "console"),
    ],
    deps: [
        pkg.Dep(name: "oct_base", path: "../../engine/base"),
        pkg.Dep(name: "oct_heap", path: "../../engine/heap"),
        pkg.Dep(name: "oct_exec", path: "../../engine/exec"),
    ],
    mk: "0.11",
)
