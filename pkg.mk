// Why: Declares the root `octavian_workspace` package manifest and its workspace members.
// What: `Package` listing all 28 engine, CLI, and tool members.
// How: Enumerates the ordered workspace member directories built and tested together under Mk 0.11.

const Package = pkg.Package(
    name: "octavian_workspace",
    mk: "0.11",
    members: [
        "engine/base",
        "engine/platform",
        "engine/heap",
        "engine/object",
        "engine/front",
        "engine/exec",
        "engine/jit",
        "engine/api",
        "engine/inspector",
        "engine/capi",
        "engine/checking",
        "cmd/octavian",
        "tools/lint",
        "tools/perimeter",
        "tools/test262",
        "tools/diff",
        "tools/fuzz",
        "tools/bench",
        "tools/mkimage",
        "tools/spectrum",
        "tools/reduce",
        "tools/ci",
        "tools/cagetest",
        "tools/abitest",
        "tools/capi",
        "tools/helios_rules",
        "tools/protosim",
        "tools/tsconf",
    ],
)
