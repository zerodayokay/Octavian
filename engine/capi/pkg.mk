// Why: Defines the `oct_capi` package manifest building the shared and static C11 ABI libraries (`octavianjs` and `octavianjs_static`).
// What: `Package` descriptor for `oct_capi` declaring dynamic/static binaries, `octavian`/`oct_inspector` dependencies, and `unsafe_modules: ["capi"]`.
// How: Isolates all C pointer and callback `unsafe` boundaries to the `capi` module so the rest of `oct_capi` remains safe Mk.

const Package = pkg.Package(
    name: "oct_capi",
    bins: [
        pkg.Bin(name: "octavianjs", root: "capi", kind: "dynamic", abi: "2"),
        pkg.Bin(name: "octavianjs_static", root: "capi", kind: "static"),
    ],
    deps: [
        pkg.Dep(name: "octavian", path: "../api"),
        pkg.Dep(name: "oct_inspector", path: "../inspector"),
    ],
    unsafe_modules: ["capi"],
    mk: "0.11",
)
