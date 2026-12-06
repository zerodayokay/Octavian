import oct_heap.roots
import oct_heap.trusted

MayCollect(h: mut roots.Heap) {
    h.CxMut().js_depth = h.Cx().js_depth +% 1
}

/// Live Ref[T] held across a mut Heap call must be rejected with E0501 (Ruling 1, L0-07).
export BadRefAcrossCollect(b: mut trusted.AgentBlock): u32 {
    var ag := b.Split()
    var h := roots.Heap.Of(mut ag)
    r := roots.MakeRef[roots.StrTag](&h, 42)
    MayCollect(mut h)
    return r.Index()
}
