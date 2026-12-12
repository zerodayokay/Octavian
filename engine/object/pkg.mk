// Why: declares the oct_object package and its layer dependencies above oct_base, oct_platform, and oct_heap.
// What: Package, the oct_object package manifest on Mk 0.11.
// How: imports only oct_base, oct_platform, and oct_heap so the object model stays below front, exec, and jit.

const Package = pkg.Package(
    name: "oct_object",
    deps: [
        pkg.Dep(name: "oct_base", path: "../base"),
        pkg.Dep(name: "oct_platform", path: "../platform"),
        pkg.Dep(name: "oct_heap", path: "../heap"),
    ],
    mk: "0.11",
)
