// Why: Defines the `oct_tool_capi` package manifest for the C ABI header generator and verifier.
// What: Package `oct_tool_capi` with binary `oct_header` rooted at `main`.
// How: Depends only on the Mk standard library to parse `api*.mk`, emit `octavian.h`, and run header/export checks.

const Package = pkg.Package(
    name: "oct_tool_capi",
    bins: [
        pkg.Bin(name: "oct_header", root: "main", subsystem: "console"),
    ],
    mk: "0.11",
)
