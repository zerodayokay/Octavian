// Why: Defines the `a24_probe` package manifest for comparing generic `oct_base.sync` against direct `Atomic[T]` codegen.
// What: Package `a24_probe` with console binary `a24_probe` and dependency on `oct_base`.
// How: Uses `oct_base` directly so release builds can verify zero-overhead monomorphization of `sync.Sync`.

const Package = pkg.Package(
    name: "a24_probe",
    bins: [
        pkg.Bin(name: "a24_probe", root: "main", subsystem: "console"),
    ],
    deps: [
        pkg.Dep(name: "oct_base", path: "../../../engine/base"),
    ],
    mk: "0.6",
)
