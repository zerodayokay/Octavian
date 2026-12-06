import oct_heap.trusted

/// A held guard cannot be overwritten by another: the first count would never be given back (C1u review; E0402).
export OverwriteCount(gate: &trusted.AgentGate, other: &trusted.AgentGate, sig: u64) {
    var c := gate.TryAcquireUser(sig) else {
        return
    }
    d := other.TryAcquireUser(sig) else {
        c.Release()
        return
    }
    c = d
    c.Release()
}
