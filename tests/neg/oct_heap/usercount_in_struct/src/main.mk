import oct_heap.trusted

struct Holder {
    c: trusted.UserCount
}

/// A struct holding a guard is linear itself: dropping the holder is refused as dropping the guard is (C1u review;
/// E0402).
export HoldAndDrop(gate: &trusted.AgentGate, sig: u64) {
    c := gate.TryAcquireUser(sig) else {
        return
    }
    h := Holder(c: c)
    _ = &h
}
