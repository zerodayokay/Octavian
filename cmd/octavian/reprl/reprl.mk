// Why: Declares the `reprl` module dependency witness between `oct_checking.fuzzio` and `shell` for `octavian_fuzz`.
// What: `Layer`.
// How: Exports `Layer()` combining `fuzzio.Layer()` and `shell.Layer()`.

import oct_checking.fuzzio
import shell

/// Stub layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + fuzzio.Layer() + shell.Layer()
}
