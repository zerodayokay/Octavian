import oct_heap.trusted

/// A guard borrows its gate (`from self`): it cannot outlive the gate whose count it holds (L-404 (1)).
export CountPastGate(): ?trusted.UserCount {
    gate := trusted.AgentGate.New()
    return gate.TryAcquireUser(0x10001)
}
