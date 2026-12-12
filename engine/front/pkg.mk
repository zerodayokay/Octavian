// Why: Defines the `oct_front` package manifest and its layered dependencies within the workspace.
// What: `Package`, depending on `oct_base`, `oct_heap`, and `oct_object` (with `oct_platform` for tests).
// How: Pins Mk version `0.9` and restricts runtime dependencies to lower engine layers.

const Package = pkg.Package(
    name: "oct_front",
    deps: [
        pkg.Dep(name: "oct_base", path: "../base"),
        pkg.Dep(name: "oct_heap", path: "../heap"),
        pkg.Dep(name: "oct_object", path: "../object"),
    ],
    test_deps: [
        pkg.Dep(name: "oct_platform", path: "../platform"),
    ],
    mk: "0.11",
)
