// Why: the checking package must stay separate from the shipping engine while testing and fuzzing it.
// What: Package manifest for oct_checking, declaring dependencies on oct_base through octavian.
// How: depends on every core engine layer and octavian so checking binaries link harnesses without polluting shipping builds.

const Package = pkg.Package(
    name: "oct_checking",
    deps: [
        pkg.Dep(name: "oct_base", path: "../base"),
        pkg.Dep(name: "oct_platform", path: "../platform"),
        pkg.Dep(name: "oct_heap", path: "../heap"),
        pkg.Dep(name: "oct_object", path: "../object"),
        pkg.Dep(name: "oct_front", path: "../front"),
        pkg.Dep(name: "oct_exec", path: "../exec"),
        pkg.Dep(name: "oct_jit", path: "../jit"),
        pkg.Dep(name: "octavian", path: "../api"),
    ],
    mk: "0.11",
)
