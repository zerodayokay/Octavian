import oct_heap.trusted

Look(c: &trusted.UserCount) {
    _ = c
}

/// A guard is not Share (`UserCount.ns`): not even a reference to it reaches another task (C1u review; E1002).
export ShareCount(io: Io, gate: &trusted.AgentGate, sig: u64) {
    c := gate.TryAcquireUser(sig) else {
        return
    }
    scope s := io.Scope() {
        s.go Look(&c)
    }
    c.Release()
}
