import oct_heap.trusted

/// Discarding the acquire's result drops a guard too (L-404 (1)).
export DiscardCount(gate: &trusted.AgentGate, sig: u64) {
    _ = gate.TryAcquireUser(sig)
}
