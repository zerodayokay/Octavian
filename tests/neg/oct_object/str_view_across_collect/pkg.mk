const Package = pkg.Package(
    name: "neg_str_view_across_collect",
    deps: [
        pkg.Dep(name: "oct_heap", path: "../../../../engine/heap"),
        pkg.Dep(name: "oct_object", path: "../../../../engine/object"),
    ],
    mk: "0.6",
)
