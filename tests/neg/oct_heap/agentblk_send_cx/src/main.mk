import oct_heap.cx
import oct_heap.trusted

UseCx(c: mut cx.Cx) {
    c.vm_sp = 0
}

/// The agent's Cx stays on the agent's task: a reference to it cannot cross to another (K6; L-380; E1001).
export SendCx(io: Io, b: mut trusted.AgentBlock) {
    var ag := b.Split()
    scope s := io.Scope() {
        s.go UseCx(ag.CxMut())
    }
}
