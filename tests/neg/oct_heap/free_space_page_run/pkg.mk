const Package = pkg.Package(
    name: "neg_free_space_page_run",
    deps: [
        pkg.Dep(name: "oct_heap", path: "../../../../engine/heap"),
        pkg.Dep(name: "oct_platform", path: "../../../../engine/platform"),
    ],
    mk: "0.6",
)
