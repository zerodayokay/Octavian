import oct_heap.trusted

Look(c: &trusted.UserCount) {
    _ = c
}

/// A guard left unreleased is refused: `Free`'s drain can never be left spinning on a leaked count (L-404 (1)).
export DropCount(gate: &trusted.AgentGate, sig: u64): bool {
    c := gate.TryAcquireUser(sig) else {
        return false
    }
    Look(&c)
    return true
}
