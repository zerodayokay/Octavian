import octavian
import oct_heap.trusted

MayCollect(h: mut octavian.Heap) {
    h.CxMut().js_depth = h.Cx().js_depth +% 1
}

/// Re-exported octavian.Ref[T] held across a mut octavian.Heap call must be rejected with E0501 (L0-28).
export BadOctRefAcrossCollect(b: mut trusted.AgentBlock): u32 {
    var ag := b.Split()
    var h := octavian.Heap.Of(mut ag)
    r: octavian.Ref[octavian.StrTag] = octavian.MakeRef[octavian.StrTag](&h, 42)
    MayCollect(mut h)
    return r.Index()
}
