const Package = pkg.Package(
    name: "neg_ref_from_noscript_across_alloc",
    deps: [
        pkg.Dep(name: "oct_heap", path: "../../../../engine/heap"),
    ],
    mk: "0.6",
)
