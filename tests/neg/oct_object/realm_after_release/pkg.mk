const Package = pkg.Package(
    name: "neg_realm_after_release",
    deps: [
        pkg.Dep(name: "oct_heap", path: "../../../../engine/heap"),
        pkg.Dep(name: "oct_object", path: "../../../../engine/object"),
    ],
    mk: "0.6",
)
