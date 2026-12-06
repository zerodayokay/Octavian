import oct_heap.roots
import oct_heap.trusted
import oct_heap.word

MayCollect(h: mut roots.Heap) {
    h.CxMut().js_depth = h.Cx().js_depth +% 1
}

/// Live RefValue held across a mut Heap call must be rejected with E0501 (02-heap.md sec 6, L0-07).
export BadRefValueAcrossCollect(b: mut trusted.AgentBlock): word.Value {
    var ag := b.Split()
    var h := roots.Heap.Of(mut ag)
    rv := roots.MakeRefValue(&h, word.Box(1.5))
    MayCollect(mut h)
    return rv.Word()
}
