// Why: Provide the package root and dependency-layer witness for the global object builtin family (ECMA-262 19.2).
// What: `Layer`.
// How: Aggregates the global function implementations (`eval`, `isNaN`, `isFinite`, `parseFloat`, `parseInt`, and the URI codecs) over `runtime`.

import builtins

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + builtins.Layer()
}
