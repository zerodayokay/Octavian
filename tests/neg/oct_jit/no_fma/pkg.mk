const Package = pkg.Package(
    name: "neg_no_fma",
    deps: [
        pkg.Dep(name: "oct_jit", path: "../../../../engine/jit"),
    ],
    mk: "0.6",
)
