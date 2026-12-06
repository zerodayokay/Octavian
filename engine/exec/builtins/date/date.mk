// Why: Root module of the `Date` builtin family connecting exact calendar arithmetic, IEEE-ordered `Make*` operations, parsing, formatting, and JS native bindings.
// What: `Layer`.
// How: Exposes `builtins.Layer` dependency witness while sibling modules separate pure `i64` millisecond calendar math (`days.mk`), `f64` spec ops (`make.mk`), allocation-free parser/formatters (`parse.mk`, `format.mk`), host clock hooks, and `Date.prototype` natives.

import builtins

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + builtins.Layer()
}
