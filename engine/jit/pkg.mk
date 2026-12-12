// Why: Defines the `oct_jit` workspace package manifest uniting layout, x86-64 macro-assembly, IC compilation, baseline/optimizing JIT tiers, and runtime installation.
// What: `Package` descriptor for `oct_jit` targeting Mk 0.11 with dependencies on `oct_base`, `oct_platform`, `oct_heap`, `oct_object`, `oct_front`, and `oct_exec`.
// How: Restricts `unsafe` strictly to the `rt` module so the assemblers, IC compiler, and JIT backends remain pure safe Mk.

const Package = pkg.Package(
    name: "oct_jit",
    deps: [
        pkg.Dep(name: "oct_base", path: "../base"),
        pkg.Dep(name: "oct_platform", path: "../platform"),
        pkg.Dep(name: "oct_heap", path: "../heap"),
        pkg.Dep(name: "oct_object", path: "../object"),
        pkg.Dep(name: "oct_front", path: "../front"),
        pkg.Dep(name: "oct_exec", path: "../exec"),
    ],
    unsafe_modules: ["rt"],
    mk: "0.11",
)
