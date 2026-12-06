const Package = pkg.Package(
    name: "neg_nodebug_overlap",
    deps: [
        pkg.Dep(name: "oct_heap", path: "../../../../engine/heap"),
        pkg.Dep(name: "oct_jit", path: "../../../../engine/jit"),
    ],
    mk: "0.6",
)
