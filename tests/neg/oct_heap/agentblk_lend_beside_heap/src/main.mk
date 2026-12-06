import oct_heap.roots
import oct_heap.trusted

/// Views lent from a Heap's Cx borrow the Heap: its Cx is unreachable while they live (`trusted.LendAgent`; review
/// F3; E0501).
export LendBesideHeap(b: mut trusted.AgentBlock) {
    var ag := b.Split()
    var h := roots.Heap.Of(mut ag)
    tok := h.AgentPoke()
    var lent := trusted.LendAgent(h.CxMut(), tok) else {
        return
    }
    h.CxMut().vm_sp = 0
    lent.TailMut().MarkTerminated()
}
