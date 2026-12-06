// Why: Root module of the Array builtin family, tying together construction, statics, prototype methods, conversions, and the shared string builder.
// What: `Layer`.
// How: Re-exports the workspace dependency witness over `builtins.Layer`; sibling files implement fast paths on lattice arrays, generic fallbacks on array-like objects, and shared `conv` and `builder` helpers.

import builtins

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + builtins.Layer()
}
