// Why: Provide the package root and dependency-layer witness for the `Math` builtin family (ECMA-262 21.3).
// What: `Layer`.
// How: Groups the pure `f64` algorithm cores (`Pow`, `Round`, `Fround`, `F16round`, `Hypot`, `Max`, `Min`, `Sign`, `Clz32`, `Imul`, `SumPrecise`, `RandomState`) with `runtime.NativeFn` wrappers.

import builtins

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + builtins.Layer()
}
