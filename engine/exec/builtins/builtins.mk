// Why: the oct_exec.builtins package needs a module-level layer witness that links the runtime and regex layers.
// What: Layer, returning the accumulated workspace layer depth across regex and runtime.
// How: imports regex and runtime and returns one plus the sum of their Layer witnesses.

import regex
import runtime

/// Stub layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + regex.Layer() + runtime.Layer()
}
