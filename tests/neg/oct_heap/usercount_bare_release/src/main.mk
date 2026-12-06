import oct_heap.trusted

/// The bare release is gone (L-404 (1)): a count is given back only by consuming its guard, so no code can end
/// another task's count (review F1).
export ReleaseWithoutGuard(gate: &trusted.AgentGate) {
    gate.ReleaseUser()
}
