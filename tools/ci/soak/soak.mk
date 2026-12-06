// Why: Reserves the `oct_tool_ci.soak` module slot for long-running soak orchestration.
// What: `Layer`, returning `1` as a workspace dependency witness.
// How: Provides a minimal module witness until extended soak scenarios are wired in.

/// Stub layer witness for workspace dependency checks.
export Layer(): int {
    return 1
}
