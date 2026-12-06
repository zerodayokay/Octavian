import oct_heap.roots
import oct_heap.trusted
import oct_object.string

MayCollect(h: mut roots.Heap) {
    h.CxMut().js_depth = h.Cx().js_depth +% 1
}

/// A string's `str` view used after a `mut Heap` call must be rejected with E0501 (01 T16, Ruling 1, L-177).
export BadViewAcrossCollect(cl: string.Cells, a: &Arena, b: mut trusted.AgentBlock): int {
    var ag := b.Split()
    var h := roots.Heap.Of(mut ag)
    v := string.View(roots.MakeRef[roots.StrTag](&h, 42), cl, a) else {
        return 0
    }
    MayCollect(mut h)
    return v.Len()
}
