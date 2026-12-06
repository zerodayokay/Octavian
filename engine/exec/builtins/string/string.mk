// Why: The builtins.string package requires a layer witness for workspace dependency verification.
//
// What: Layer.
//
// How: Sums lower-layer dependency witnesses.

import builtins
import builtins.math
import oct_base.unicode
import runtime

/// Stub layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + builtins.Layer() + math.Layer() + unicode.Layer() + runtime.Layer()
}
