const Package = pkg.Package(
    name: "neg_helios_realm_overlap",
    deps: [
        pkg.Dep(name: "oct_heap", path: "../../../../engine/heap"),
        pkg.Dep(name: "oct_object", path: "../../../../engine/object"),
        pkg.Dep(name: "oct_jit", path: "../../../../engine/jit"),
    ],
    mk: "0.6",
)
