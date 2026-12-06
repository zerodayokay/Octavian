// Why: Provides the `builtins.json` package layer witness.
// What: `Layer`.
// How: Chains `builtins.Layer()` for workspace dependency ordering; `JSON.parse`, `JSON.rawJSON`, `JSON.isRawJSON`, and `JSON.stringify` live in sibling files of this package.

import builtins

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + builtins.Layer()
}
