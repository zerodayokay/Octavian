import oct_heap.trusted

/// Views lent from the Cx and the token borrow the views they came from: the views' own tail is unreachable while the
/// lent `Agent` lives (`trusted.LendAgent`; review F3; E0501).
export LendBesideViews(b: mut trusted.AgentBlock) {
    var ag := b.Split()
    tok := ag.AgentPoke()
    var lent := trusted.LendAgent(ag.CxMut(), tok) else {
        return
    }
    ag.TailMut().MarkTerminated()
    lent.TailMut().MarkTerminated()
}
