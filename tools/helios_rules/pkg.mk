// Why: Defines the `oct_tool_helios_rules` package manifest for the Helios IR rule matcher and SMT generator.
// What: Package `oct_tool_helios_rules` with console binary `oct_helios_rules` and dependency on `oct_front`.
// How: Links `oct_front` for shared arena/text utilities without depending on `oct_jit` itself.

const Package = pkg.Package(
    name: "oct_tool_helios_rules",
    bins: [
        pkg.Bin(name: "oct_helios_rules", root: "main", subsystem: "console"),
    ],
    deps: [
        pkg.Dep(name: "oct_front", path: "../../engine/front"),
    ],
    mk: "0.11",
)
