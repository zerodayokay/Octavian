// Why: Bridges the runtime panic hook in shell binaries to `octavian.WriteCrashReport` before process exit.
// What: `MkPanicHook` and `Layer`.
// How: Exports `MkPanicHook` as `extern` so the Mk runtime invokes it on panic and forwards `PanicInfo` directly to the engine crash reporter.

import octavian
import std.runtime

/// Receives a panic report in the shell binaries before exit and forwards it to `octavian.WriteCrashReport`.
export extern MkPanicHook(info: &runtime.PanicInfo) {
    octavian.WriteCrashReport(info)
}

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + octavian.Layer()
}
