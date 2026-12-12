// Why: Defines the `oct_tool_diff` package manifest for differential testing, JS test generation, and cross-engine voting.
// What: Package `oct_tool_diff` with binary `oct_diff` rooted at `main` and dependency `ecmaregex`.
// How: Separates pure differential comparison (`diff`), deterministic program generation (`jsgen`), peer-shell voting (`xeng`), and CLI/batch orchestration (`main`).

const Package = pkg.Package(
    name: "oct_tool_diff",
    bins: [
        pkg.Bin(name: "oct_diff", root: "main", subsystem: "console"),
    ],
    deps: [
        pkg.Dep(name: "ecmaregex", kit: "ecmaregex"),
    ],
    mk: "0.11",
)
