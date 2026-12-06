// Why: Provides the `builtins.errors` package layer witness.
// What: `Layer`.
// How: Chains `builtins.Layer()` for workspace dependency ordering; constructor, prototype, and stack helpers live in sibling files of this package.

import builtins

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + builtins.Layer()
}
