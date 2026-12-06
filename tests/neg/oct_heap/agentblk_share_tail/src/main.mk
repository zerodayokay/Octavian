import oct_heap.trusted

Read(t: &trusted.AgentTail) {
    _ = t.Terminated()
}

/// The agent tail is not Share: a shared reference to it cannot reach another task (`AgentTail.ns`, K6; review F2;
/// E1002).
export ShareTail(io: Io, b: mut trusted.AgentBlock) {
    ag := b.Split()
    scope s := io.Scope() {
        s.go Read(ag.Tail())
    }
}
