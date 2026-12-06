import oct_heap.trusted

/// A guard is linear: a second binding moves it, so one count is never given back twice (L-404 (1)).
export CopyCount(gate: &trusted.AgentGate, sig: u64) {
    c := gate.TryAcquireUser(sig) else {
        return
    }
    d := c
    d.Release()
    c.Release()
}
