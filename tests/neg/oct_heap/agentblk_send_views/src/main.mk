import oct_heap.trusted

UseViews(a: trusted.Agent) {
    _ = a.Pending()
}

/// The agent's views stay on the agent's task (K6): they are not Send (spawn_views_marked; L-352; E1001).
export SendViews(io: Io, b: mut trusted.AgentBlock) {
    scope s := io.Scope() {
        s.go UseViews(b.Split())
    }
}
