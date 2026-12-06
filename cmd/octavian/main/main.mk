// Why: Entry point for the shipping `octavian` CLI binary without checking or fuzzing instrumentation.
// What: `Layer` and `Main`.
// How: Links the panic hook witness and hands control to `shell.RunMain(sys, shell.ShippingConfig())`.

import hook
import shell

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + hook.Layer() + shell.Layer()
}

/// Entry point for the shipping `octavian` binary (no checking modules linked).
export Main(sys: &System) {
    _ = hook.Layer()
    shell.RunMain(sys, shell.ShippingConfig())
}
