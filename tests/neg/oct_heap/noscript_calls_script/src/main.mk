import oct_heap.roots

MayRunScript(h: mut roots.Heap) {
    h.CxMut().js_depth = h.Cx().js_depth +% 1
}

/// NoScript-only function cannot pass mut NoScript where mut Heap is required (06 B8, A-39 -> E0301).
export BadNoScriptCallsScript(ns: mut roots.NoScript) {
    MayRunScript(mut *ns)
}
