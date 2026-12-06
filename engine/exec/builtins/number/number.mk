// Why: Provide the package root and dependency-layer witness for the `Number` and `Boolean` builtin family (ECMA-262 20.3, 21.1).
// What: `Layer`.
// How: Groups the constructors and statics (`ctor.mk`) with `%Number.prototype%` formatting methods (`proto.mk`) over `oct_base.num`.

import builtins

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + builtins.Layer()
}
