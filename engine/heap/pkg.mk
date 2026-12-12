// Why: oct_heap is built as an Mk package with explicit dependency and unsafe-module boundaries.
// What: Package: the oct_heap manifest declaring dependencies on oct_base and oct_platform and listing the modules permitted to use unsafe.
// How: Only cage, trusted, stack, and shared_mem may contain unsafe code; all other heap modules, including halo, remain 100% safe Mk.

const Package = pkg.Package(
    name: "oct_heap",
    deps: [
        pkg.Dep(name: "oct_base", path: "../base"),
        pkg.Dep(name: "oct_platform", path: "../platform"),
    ],
    unsafe_modules: ["cage", "trusted", "stack", "shared_mem"],
    mk: "0.11",
)
