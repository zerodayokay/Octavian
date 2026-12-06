// Why: Root module of the `Function` builtin family providing the workspace layer witness over `builtins`.
// What: `Layer`.
// How: Exposes `builtins.Layer` witness for dependency checks; `ctor.mk` and `proto.mk` implement the constructor and `%Function.prototype%` methods.

import builtins

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + builtins.Layer()
}
