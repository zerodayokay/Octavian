import oct_heap.trusted

Mark(t: mut trusted.AgentTail) {
    t.MarkTerminated()
}

/// The agent tail's words are agent-only: a `mut AgentTail` cannot reach another task (`AgentTail.ns`, K6; review
/// F2; E1001).
export SendTail(io: Io, b: mut trusted.AgentBlock) {
    var ag := b.Split()
    scope s := io.Scope() {
        s.go Mark(ag.TailMut())
    }
}
