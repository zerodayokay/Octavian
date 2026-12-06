const Package = pkg.Package(
    name: "neg_helios_active_env_loan",
    deps: [
        pkg.Dep(name: "oct_exec", path: "../../../../engine/exec"),
        pkg.Dep(name: "oct_heap", path: "../../../../engine/heap"),
        pkg.Dep(name: "oct_jit", path: "../../../../engine/jit"),
    ],
    mk: "0.6",
)
