import oct_heap.trusted

Eat(b: trusted.AgentBlock) {
    _ = b.Free()
}

/// The block stays on the agent's task (K6): it is not Send (send_block; L-352; E1001).
export SendBlock(io: Io, b: trusted.AgentBlock) {
    scope s := io.Scope() {
        s.go Eat(b)
    }
}
