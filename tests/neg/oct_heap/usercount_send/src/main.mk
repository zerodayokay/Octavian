import oct_heap.trusted

Hold(c: trusted.UserCount) {
    c.Release()
}

/// A guard stays on the task that took it (`UserCount.ns`): a count never crosses a scheduling point (04 11.1;
/// L-404 (1)).
export SendCount(io: Io, gate: &trusted.AgentGate, sig: u64) {
    c := gate.TryAcquireUser(sig) else {
        return
    }
    scope s := io.Scope() {
        s.go Hold(c)
    }
}
