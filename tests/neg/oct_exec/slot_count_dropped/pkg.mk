const Package = pkg.Package(
    name: "neg_slot_count_dropped",
    deps: [
        pkg.Dep(name: "oct_exec", path: "../../../../engine/exec"),
        pkg.Dep(name: "oct_heap", path: "../../../../engine/heap"),
    ],
    mk: "0.6",
)
