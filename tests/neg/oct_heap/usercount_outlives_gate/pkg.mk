const Package = pkg.Package(
    name: "neg_usercount_outlives_gate",
    deps: [
        pkg.Dep(name: "oct_heap", path: "../../../../engine/heap"),
    ],
    mk: "0.6",
)
