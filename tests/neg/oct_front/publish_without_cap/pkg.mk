const Package = pkg.Package(
    name: "neg_publish_without_cap",
    deps: [
        pkg.Dep(name: "oct_front", path: "../../../../engine/front"),
        pkg.Dep(name: "oct_heap", path: "../../../../engine/heap"),
    ],
    mk: "0.6",
)
