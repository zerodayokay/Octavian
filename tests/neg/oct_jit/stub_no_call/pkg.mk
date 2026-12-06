const Package = pkg.Package(
    name: "neg_stub_no_call",
    deps: [
        pkg.Dep(name: "oct_jit", path: "../../../../engine/jit"),
    ],
    mk: "0.6",
)
