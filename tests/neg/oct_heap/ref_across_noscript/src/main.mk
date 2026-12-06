import oct_heap.roots
import oct_heap.trusted

AllocOnly(ns: mut roots.NoScript) {
    ns.CxMut().alloc_top = ns.Cx().alloc_top +% 8
}

/// Live Ref[T] held across mut Heap -> NoScript reborrow must be rejected with E0501 (A-39, C13).
export BadRefAcrossNoScript(b: mut trusted.AgentBlock): u32 {
    var ag := b.Split()
    var h := roots.Heap.Of(mut ag)
    r := roots.MakeRef[roots.CellTag](&h, 7)
    var ns := h.NoScript()
    AllocOnly(mut ns)
    return r.Index()
}
