import octavian

InspectAgent(a: &octavian.Agent) {
    _ = a.Slot()
}

/// octavian.Agent is Send, not Share: &octavian.Agent cannot cross a task boundary (06-embedding.md section 2, K1 -> E1002).
export BadShareOctAgent(io: Io, a: &octavian.Agent) {
    scope s := io.Scope() {
        s.go InspectAgent(a)
    }
}
