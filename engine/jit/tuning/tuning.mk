// Why: downstream JIT packages need a package-level dependency witness for tuning constants.
//
// What: Layer, the dependency witness for the tuning package.
//
// How: returns the constant 1 so dependent packages can reference tuning.Layer().

/// Stub layer witness for workspace dependency checks.
export Layer(): int {
    return 1
}
