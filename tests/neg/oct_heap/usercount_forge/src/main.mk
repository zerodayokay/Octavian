import oct_heap.trusted

/// Only the gate mints a guard: its fields are private, so a guard for a count never taken cannot be built and
/// released (L-404 (1)).
export ForgeCount(gate: &trusted.AgentGate) {
    c := trusted.UserCount(gate: gate, ns: [])
    c.Release()
}
