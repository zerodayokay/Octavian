import oct_heap.trusted

/// Every `mut Cx` of a block is a reborrow of the whole views, so the views' tail is unreachable while it lives: the
/// invariant `trusted.LendAgent`'s derived tail rests on (L-390; E0501).
export TailBesideCx(b: mut trusted.AgentBlock) {
    var ag := b.Split()
    c := ag.CxMut()
    ag.TailMut().MarkTerminated()
    c.vm_sp = 0
}
