// Why: Verifies that `cdrive.Run` executes `abitest_main` cleanly across repeated in-process runs.
// What: A `test` block confirming `Run()` resets failure state and returns `0` twice in sequence.
// How: Imports `oct_capi.capi` to ensure C ABI exports are linked into the test binary before calling `Run()`.

import oct_capi.capi

test "K16: abitest_main starts each run from zero failures, so the suite runs in process more than once" {
    // oct_capi's exports, which abitest.c calls, are linked through this import.
    _ = capi.AbiVersion
    Assert(Run() == 0)
    Assert(Run() == 0)
}
