// Why: Provide the package root and dependency-layer witness for the `Object` builtin family and shared Clause 7 conversion adapters.
// What: `Layer`.
// How: Exposes `Layer()` for workspace dependency checks over `builtins`.

import builtins

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + builtins.Layer()
}
