// Why: Provide the package root and dependency-layer witness for the ECMA-402 `Intl` builtin family.
// What: `Layer`.
// How: Exposes `Layer()` for workspace dependency checks until `Intl` builtins are implemented.

import builtins

/// Stub layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + builtins.Layer()
}
