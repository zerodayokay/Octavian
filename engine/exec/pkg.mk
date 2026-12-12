// Why: oct_exec hosts the execution engine (Ray interpreter, agents, inline caches, structured serialization, and stack/tier tuning) with strict upward-only dependencies.
// What: Package, the oct_exec manifest declaring dependencies on oct_base, oct_platform, oct_heap, oct_object, and oct_front, plus ecmaregex for tests.
// How: compilers above oct_exec stay outside deps; test-only dependencies sit in test_deps.

const Package = pkg.Package(
    name: "oct_exec",
    deps: [
        pkg.Dep(name: "oct_base", path: "../base"),
        pkg.Dep(name: "oct_platform", path: "../platform"),
        pkg.Dep(name: "oct_heap", path: "../heap"),
        pkg.Dep(name: "oct_object", path: "../object"),
        pkg.Dep(name: "oct_front", path: "../front"),
    ],
    test_deps: [
        pkg.Dep(name: "ecmaregex", kit: "ecmaregex"),
    ],
    mk: "0.11",
)
