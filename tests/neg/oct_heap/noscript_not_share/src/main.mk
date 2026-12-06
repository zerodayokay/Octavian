import oct_heap.roots
import oct_heap.trusted

WorkerNs(ns: &roots.NoScript) {
    _ = ns.Cx().alloc_top
}

/// Non-carrier Cell[u8] keeps NoScript !Share so &NoScript cannot cross a task boundary (06 B5 -> E1002).
export BadShareNoScript(io: Io, b: mut trusted.AgentBlock) {
    var ag := b.Split()
    var h := roots.Heap.Of(mut ag)
    var ns := h.NoScript()
    scope s := io.Scope() {
        s.go WorkerNs(&ns)
    }
}
