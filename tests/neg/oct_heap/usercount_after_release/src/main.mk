import oct_heap.trusted

/// `Release` consumes the guard: a second release of the same count is refused (L-404 (1)).
export ReleaseTwice(gate: &trusted.AgentGate, sig: u64) {
    c := gate.TryAcquireUser(sig) else {
        return
    }
    c.Release()
    c.Release()
}
