import oct_heap.trusted

ReadViews(a: &trusted.Agent) {
    _ = a.Pending()
}

/// The agent's views are not Share: a reference to them cannot reach another task (K6, L-380; review; E1002).
export ShareViews(io: Io, b: mut trusted.AgentBlock) {
    ag := b.Split()
    scope s := io.Scope() {
        s.go ReadViews(&ag)
    }
}
