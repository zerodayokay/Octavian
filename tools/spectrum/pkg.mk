// Why: Defines the `oct_tool_spectrum` package manifest for Spectrum compile-time fuel and check-time measurement.
// What: Package `oct_tool_spectrum` with console binary `oct_spectrum` and dependency on `oct_front`.
// How: Links `oct_front.spectrum.gens` to measure and track generator compile budgets across workspace growth.

const Package = pkg.Package(
    name: "oct_tool_spectrum",
    bins: [
        pkg.Bin(name: "oct_spectrum", root: "main", subsystem: "console"),
    ],
    deps: [
        pkg.Dep(name: "oct_front", path: "../../engine/front"),
    ],
    mk: "0.11",
)
