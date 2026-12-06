import oct_heap.roots
import oct_heap.trusted

UseHeap(h: mut roots.Heap) {
    h.CxMut().vm_sp = 0
}

/// `mut Heap` carries the agent's views, so it stays on the agent's task too (K6; spawn_heap; L-352; E1001).
export SendHeap(io: Io, b: mut trusted.AgentBlock) {
    var ag := b.Split()
    var h := roots.Heap.Of(mut ag)
    scope s := io.Scope() {
        s.go UseHeap(mut h)
    }
}
