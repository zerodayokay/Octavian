const Package = pkg.Package(
    name: "neg_oct_heap_not_share",
    deps: [
        pkg.Dep(name: "octavian", path: "../../../../engine/api"),
        pkg.Dep(name: "oct_heap", path: "../../../../engine/heap"),
    ],
    mk: "0.6",
)
