import oct_heap.trusted

/// Reassigning the `mut Cx` a lend came through ends only the loans under it: the reborrow keeps the first views
/// borrowed, so their tail stays unreachable while the lent `Agent` lives (R15; `trusted.LendAgent`; review F3;
/// E0501).
export LendReassign(a: mut trusted.AgentBlock, b: mut trusted.AgentBlock) {
    var va := a.Split()
    var vb := b.Split()
    tok := va.AgentPoke()
    var c := va.CxMut()
    var lent := trusted.LendAgent(mut *c, tok) else {
        return
    }
    c = vb.CxMut()
    va.TailMut().MarkTerminated()
    lent.TailMut().MarkTerminated()
    c.vm_sp = 0
}
