import oct_heap.trusted

ReadToken(ap: ?trusted.AgentPoke) {
    if t := ap {
        _ = t.Pending()
    }
}

/// The poke token stays on the agent's task inside a value too: an option holding it is not Send (K2, K3, L-390;
/// review; E1001).
export SendTokenOption(io: Io, b: mut trusted.AgentBlock) {
    ag := b.Split()
    scope s := io.Scope() {
        s.go ReadToken(some(ag.AgentPoke()))
    }
}
