const Package = pkg.Package(
    name: "neg_agentblk_forge_claim",
    deps: [
        pkg.Dep(name: "oct_heap", path: "../../../../engine/heap"),
        pkg.Dep(name: "oct_platform", path: "../../../../engine/platform"),
    ],
    mk: "0.6",
)
