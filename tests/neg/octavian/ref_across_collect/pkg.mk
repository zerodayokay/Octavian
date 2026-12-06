const Package = pkg.Package(
    name: "neg_oct_ref_across_collect",
    deps: [
        pkg.Dep(name: "octavian", path: "../../../../engine/api"),
        pkg.Dep(name: "oct_heap", path: "../../../../engine/heap"),
    ],
    mk: "0.6",
)
