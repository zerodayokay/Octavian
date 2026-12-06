// Why: The builtins.symbol package requires a layer witness for workspace dependency checks.
//
// What: Layer.
//
// How: Returns the package layer depth over oct_object.symbol and runtime.

import builtins

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + builtins.Layer()
}
