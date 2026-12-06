import octavian
import oct_heap.trusted

Worker(h: &octavian.Heap) {
    _ = h.Marker()
}

/// Re-exported &octavian.Heap is !Share so it cannot cross a task boundary (06 B5 -> E1002).
export BadShareOctHeap(io: Io, b: mut trusted.AgentBlock) {
    var ag := b.Split()
    var h := octavian.Heap.Of(mut ag)
    scope s := io.Scope() {
        s.go Worker(&h)
    }
}
