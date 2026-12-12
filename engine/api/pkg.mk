// Why: the public octavian Mk API package must depend cleanly on the core engine layers without cycles.
// What: Package manifest for octavian declaring dependencies from oct_base through oct_jit.
// How: layers octavian above oct_exec and oct_jit while keeping checking and C ABI packages outside it.

const Package = pkg.Package(
    name: "octavian",
    deps: [
        pkg.Dep(name: "oct_base", path: "../base"),
        pkg.Dep(name: "oct_platform", path: "../platform"),
        pkg.Dep(name: "oct_heap", path: "../heap"),
        pkg.Dep(name: "oct_object", path: "../object"),
        pkg.Dep(name: "oct_front", path: "../front"),
        pkg.Dep(name: "oct_exec", path: "../exec"),
        pkg.Dep(name: "oct_jit", path: "../jit"),
    ],
    mk: "0.11",
)
