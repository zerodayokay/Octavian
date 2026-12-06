import oct_heap.roots
import oct_heap.trusted

AllocOnly(ns: mut roots.NoScript) {
    ns.CxMut().alloc_top = ns.Cx().alloc_top +% 8
}

/// Live Ref[T] tied to &NoScript held across a mut NoScript call must be rejected with E0501 (A-39).
export BadRefFromNoScriptAcrossAlloc(b: mut trusted.AgentBlock): u32 {
    var ag := b.Split()
    var h := roots.Heap.Of(mut ag)
    var ns := h.NoScript()
    r := roots.MakeRefNoScript[roots.CellTag](&ns, 19)
    AllocOnly(mut ns)
    return r.Index()
}
