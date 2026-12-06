// Why: the shell fuzz binary imports oct_checking.targets as its single root for checking-only targets and tables.
// What: Layer witness uniting cov, ray, rt, spectrum, and table.
// How: links the spectrum differential target and the shared target lookup table.

import cov
import oct_exec.ray
import oct_exec.rt

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + cov.Layer() + ray.Layer() + rt.Layer()
}
