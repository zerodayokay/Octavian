import oct_heap.trusted

/// Taking a guard apart outside its module would end it without the release (L-404 (1)).
export DestructureCount(gate: &trusted.AgentGate, sig: u64) {
    c := gate.TryAcquireUser(sig) else {
        return
    }
    trusted.UserCount(gate: _, ns: _) := c
}
