// Why: Measure repeated requests on the public embedding surface.
// What: A standalone executable linked to the engine under test.
// How: Build the same sources against each checkout.

const Package = pkg.Package(
    name: "oct_eval_bench",
    deps: [
        pkg.Dep(name: "octavian", path: "../../../engine/api"),
        pkg.Dep(name: "oct_heap", path: "../../../engine/heap"),
    ],
    bins: [pkg.Bin(name: "oct_eval_bench", root: "main", subsystem: "console")],
    mk: "0.11",
)
