// Why: Defines the `oct_shell` package manifest for the shipping, checking, and fuzzing CLI binaries.
// What: Package `oct_shell` with binaries `octavian`, `octavian_check`, and `octavian_fuzz`, dependencies on `octavian`, `oct_inspector`, and `oct_checking`, and `unsafe_modules: ["hook"]`.
// How: Isolates the single `unsafe` panic-hook forwarder in `hook` while keeping all shell, Test262, inspector, and fuzz runner modules safe.

const Package = pkg.Package(
    name: "oct_shell",
    bins: [
        pkg.Bin(name: "octavian", root: "main", subsystem: "console"),
        pkg.Bin(name: "octavian_check", root: "check", subsystem: "console"),
        pkg.Bin(name: "octavian_fuzz", root: "fuzz", subsystem: "console"),
    ],
    deps: [
        pkg.Dep(name: "octavian", path: "../../engine/api"),
        pkg.Dep(name: "oct_inspector", path: "../../engine/inspector"),
        pkg.Dep(name: "oct_checking", path: "../../engine/checking"),
    ],
    unsafe_modules: ["hook"],
    mk: "0.11",
)
