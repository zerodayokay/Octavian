import oct_heap.trusted

/// Views lent from re-lent views (`Agent.Lend`) borrow those: their tail is unreachable while the lent `Agent` lives
/// (`trusted.LendAgent`; review F3; E0501).
export LendBesideLend(b: mut trusted.AgentBlock) {
    var ag := b.Split()
    tok := ag.AgentPoke()
    var re := ag.Lend()
    var lent := trusted.LendAgent(re.CxMut(), tok) else {
        return
    }
    re.TailMut().MarkTerminated()
    lent.TailMut().MarkTerminated()
}
