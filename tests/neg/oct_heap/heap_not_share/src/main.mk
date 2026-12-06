import oct_heap.roots
import oct_heap.trusted

Worker(h: &roots.Heap) {
    _ = h.Marker()
}

/// Non-carrier Cell[u8] keeps Heap !Share so &Heap cannot cross a task boundary (06 B5 -> E1002).
export BadShareHeap(io: Io, b: mut trusted.AgentBlock) {
    var ag := b.Split()
    var h := roots.Heap.Of(mut ag)
    scope s := io.Scope() {
        s.go Worker(&h)
    }
}
