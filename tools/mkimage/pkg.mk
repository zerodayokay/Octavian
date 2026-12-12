// Why: Defines the `oct_tool_mkimage` package manifest for the binary boot-snapshot tool.
// What: Package `oct_tool_mkimage` with console binary `oct_mkimage` and dependency on `octavian`.
// How: Links the public `octavian` embedding API to capture, verify, and benchmark `"OCTI"` heap snapshots.

const Package = pkg.Package(
    name: "oct_tool_mkimage",
    bins: [
        pkg.Bin(name: "oct_mkimage", root: "main", subsystem: "console"),
    ],
    deps: [
        pkg.Dep(name: "octavian", path: "../../engine/api"),
    ],
    mk: "0.11",
)
