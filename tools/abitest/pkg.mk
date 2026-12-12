// Why: Defines the `oct_tool_abitest` package manifest for the C ABI conformance runner.
// What: Package `oct_tool_abitest` with binary `oct_abitest`, `c/abitest.c`, and `unsafe_modules: ["cdrive"]`.
// How: Links against `oct_capi`, `octavian`, and `oct_checking`, isolating C FFI entry points inside `cdrive`.

const Package = pkg.Package(
    name: "oct_tool_abitest",
    bins: [
        pkg.Bin(name: "oct_abitest", root: "main", subsystem: "console"),
    ],
    deps: [
        pkg.Dep(name: "oct_capi", path: "../../engine/capi"),
        pkg.Dep(name: "octavian", path: "../../engine/api"),
        pkg.Dep(name: "oct_checking", path: "../../engine/checking"),
    ],
    c_sources: [
        pkg.CSource(path: "c/abitest.c"),
    ],
    unsafe_modules: ["cdrive"],
    mk: "0.11",
)
